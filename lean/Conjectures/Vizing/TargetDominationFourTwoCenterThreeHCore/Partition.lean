import Conjectures.Vizing.TargetDominationFourTwoCenterThreeHCore.Foundation

section
-- VzTickets
/-!
A direct proof of the partition inequality of S. M. Seager, Congressus
Numerantium 132 (1998), 85–91. This argument uses a family of local
covers and a single application of Hall's theorem.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}

def Pay (H : SimpleGraph W) (P R B T : Finset W) (n : ℕ) : Prop :=
  ∃ D X Y : Finset W, D.card + X.card + Y.card ≤ n ∧
    ∀ w ∈ T, (Sees H P w ∨ Sees H D w) ∧
      (w ∈ R → Sees H X w) ∧ (w ∈ B → Sees H Y w)

theorem Pay.weaken {m n : ℕ} (a : Pay H P R B S m)
    (b : T ⊆ S) (c : m ≤ n) : Pay H P R B T n := by
  obtain ⟨d,x,y,h,k⟩ := a
  exact ⟨d,x,y,h.trans c,fun w hw => k w (b hw)⟩

theorem Pay.join {m n : ℕ} (a : Pay H P R B S m) (b : Pay H P R B T n) :
    Pay H P R B (S ∪ T) (m + n) := by
  obtain ⟨d,x,y,h,k⟩ := a
  obtain ⟨e,z,t,i,l⟩ := b
  refine ⟨d ∪ e, x ∪ z, y ∪ t, ?_, ?_⟩
  · have := card_union_le d e
    have := card_union_le x z
    have := card_union_le y t
    omega
  intro w hw
  rcases mem_union.mp hw with hw|hw
  · obtain ⟨hd,hx,hy⟩ := k w hw
    exact ⟨hd.imp_right (·.mono subset_union_left),
      fun r => (hx r).mono subset_union_left,fun r => (hy r).mono subset_union_left⟩
  · obtain ⟨hd,hx,hy⟩ := l w hw
    exact ⟨hd.imp_right (·.mono subset_union_right),
      fun r => (hx r).mono subset_union_right,fun r => (hy r).mono subset_union_right⟩

theorem pay_empty : Pay H P R B ∅ 0 :=
  ⟨∅,∅,∅,by simp,by simp⟩

theorem Pay.flip {n : ℕ} (a : Pay H P R B S n) :
    Pay H P B R S n := by
  obtain ⟨d,x,y,h,k⟩ := a
  exact ⟨d,y,x,by omega, fun w hw => ⟨(k w hw).1,(k w hw).2.2,(k w hw).2.1⟩⟩

theorem pay_sum {ι : Type} (F : Finset ι) (t : ι → Finset W) (f : ι → ℕ)
    (h : ∀ a ∈ F, Pay H P R B (t a) (f a)) :
    Pay H P R B (F.biUnion t) (∑ a ∈ F, f a) := by
  induction F using Finset.induction_on with
  | empty => simpa using (pay_empty (H := H) (P := P) (R := R) (B := B))
  | @insert i F hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (h i (mem_insert_self ..)).join (ih fun a ha => h a (mem_insert_of_mem ha))

def inc (H : SimpleGraph W) (x : W) (C : Finset W) :=
  (C.filter (H.Adj x)).card

def Supply (H : SimpleGraph W) (P R B A U T : Finset W) : Prop :=
  (∑ x ∈ A, inc H x U) ≤ 2 ∧ Pay H P R B T U.card ∧
    ∀ x ∈ A, 0 < inc H x U → Pay H P R B (insert x T) U.card

def Pool (H : SimpleGraph W) (P R B A U T : Finset W) (n : ℕ) : Prop :=
  ∃ F : Finset (Finset W × Finset W),
    (∀ q ∈ F, Supply H P R B A q.1 q.2) ∧
    (∑ q ∈ F, q.1.card) ≤ n ∧ U ⊆ F.biUnion Prod.fst ∧ T ⊆ F.biUnion Prod.snd

theorem pool_empty : Pool H P R B A ∅ ∅ 0 :=
  ⟨∅,by simp,by simp,by simp,by simp⟩

theorem Supply.pool (h : Supply H P R B A U T) :
    Pool H P R B A U T U.card := by
  exact ⟨{(U,T)}, by simpa using h, by simp, by simp, by simp⟩

theorem Pool.merge {U' T' : Finset W} {n m : ℕ}
    (a : Pool H P R B A U T n) (b : Pool H P R B A U' T' m) :
    Pool H P R B A (U ∪ U') (T ∪ T') (n + m) := by
  obtain ⟨F,h,c,d,k⟩ := a
  obtain ⟨G,i,e,f,l⟩ := b
  refine ⟨F ∪ G, fun q hq => (mem_union.mp hq).elim (h q) (i q), ?_, ?_, ?_⟩
  · have t := sum_union_inter (s₁ := F) (s₂ := G) (f := fun q => q.1.card)
    omega
  · rw [union_biUnion]
    exact union_subset_union d f
  · rw [union_biUnion]
    exact union_subset_union k l

theorem Pool.weaken {U' T' : Finset W} {n m : ℕ}
    (a : Pool H P R B A U T n) (b : U' ⊆ U) (c : T' ⊆ T) (d : n ≤ m) :
    Pool H P R B A U' T' m := by
  obtain ⟨F,h,s,p,q⟩ := a
  exact ⟨F,h,s.trans d,b.trans p,c.trans q⟩

theorem Pool.finish {n : ℕ} (a : Pool H P R B A U T n)
    (deg : ∀ x ∈ A, 2 ≤ inc H x U) :
    Pay H P R B (T ∪ A) n := by
  obtain ⟨F,good,c,d,k⟩ := a
  let choices (x : A) := F.filter fun q => 0 < inc H x.val q.1
  have hall (M : Finset A) : M.card ≤ (M.biUnion choices).card := by
    let G := M.biUnion choices
    have gf : G ⊆ F := by
      intro q hq
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp hq
      exact (mem_filter.mp hx).1
    have lo (x : A) (hx : x ∈ M) :
        2 ≤ ∑ q ∈ G, inc H x.val q.1 := by
      refine (deg x.val x.property).trans ?_
      unfold inc
      refine le_trans (card_le_card ?_) (card_biUnion_le
        (s := G) (t := fun q => q.1.filter (H.Adj x.val)))
      intro y hy
      obtain ⟨yu,xy⟩ := mem_filter.mp hy
      obtain ⟨q,qf,yq⟩ := mem_biUnion.mp (d yu)
      refine mem_biUnion.mpr ⟨q,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
        ⟨qf,card_pos.mpr ⟨y,mem_filter.mpr ⟨yq,xy⟩⟩⟩⟩,mem_filter.mpr ⟨yq,xy⟩⟩
    have hi (q : Finset W × Finset W) (hq : q ∈ G) :
        (∑ x ∈ M, inc H x.val q.1) ≤ 2 := by
      have hp : M.image Subtype.val ⊆ A := by
        intro y hy
        obtain ⟨x,_,rfl⟩ := mem_image.mp hy
        exact x.property
      have t := sum_le_sum_of_subset_of_nonneg (f := fun x => inc H x q.1)
        hp (by intros; exact Nat.zero_le _)
      rw [sum_image (fun _ _ _ _ hij => Subtype.ext hij)] at t
      exact t.trans (good q (gf hq)).1
    have l := sum_le_sum lo
    rw [sum_comm] at l
    have hh := l.trans (sum_le_sum hi)
    simp only [sum_const,smul_eq_mul] at hh
    exact Nat.le_of_mul_le_mul_right hh (by decide)
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  let t (q : Finset W × Finset W) : Finset W :=
    if h : ∃ x : A, f x = q then insert h.choose.val q.2 else q.2
  have pay (q) (hq : q ∈ F) : Pay H P R B (t q) q.1.card := by
    unfold t
    split
    next h =>
      have hc := (mem_filter.mp (ok h.choose)).2
      rw [h.choose_spec] at hc
      exact (good q hq).2.2 _ h.choose.property hc
    next => exact (good q hq).2.1
  refine (pay_sum F t (fun q => q.1.card) pay).weaken ?_ c
  intro y hy
  rcases mem_union.mp hy with h|h
  · obtain ⟨q,hq,hv⟩ := mem_biUnion.mp (k h)
    refine mem_biUnion.mpr ⟨q,hq,?_⟩
    unfold t
    split
    · exact mem_insert_of_mem hv
    · exact hv
  · let x : A := ⟨y,h⟩
    refine mem_biUnion.mpr ⟨f x,(mem_filter.mp (ok x)).1,?_⟩
    have hh : ∃ z : A, f z = f x := ⟨x,rfl⟩
    rw [show t (f x) = _ from dite_eq_left hh,inj hh.choose_spec]
    exact mem_insert_self .. 

end Vz.Part
end
end

section
-- VzPack
/-! Pairing the two-edge paths that meet a common high vertex. -/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}

variable {J : Finset W} {u v x y z : W}

def Opp (R B : Finset W) (x y : W) : Prop :=
  (x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R)

theorem Opp.symm (h : Opp R B x y) : Opp R B y x :=
  h.elim (fun a => .inr a.symm) (fun a => .inl a.symm)

def Short (H : SimpleGraph W) (J P R B : Finset W) (x : W) : Prop :=
  ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧
    (∀ w ∈ J, H.Adj x w ↔ w = u ∨ w = v) ∧ Opp R B u x ∧ Opp R B v x

theorem Short.across (s : Short H J P R B x) (h : y ∈ J) (e : H.Adj y x) :
    Opp R B y x := by
  obtain ⟨u,_,v,_,_,n,a,b⟩ := s
  rcases (n y h).mp e.symm with rfl|rfl
  · exact a
  · exact b

theorem Short.inc_le (s : Short H J P R B x)
    (ha : A ⊆ J) (hu : u ∈ J) (eu : H.Adj u x) (nu : u ∉ A) :
    inc H x A ≤ 1 := by
  obtain ⟨v,_,w,_,_,n,_,_⟩ := s
  refine card_le_one_iff.mpr ?_
  intro i j hi hj
  obtain ⟨ia,ei⟩ := mem_filter.mp hi
  obtain ⟨ja,ej⟩ := mem_filter.mp hj
  have := (n i (ha ia)).mp ei
  have := (n j (ha ja)).mp ej
  have := (n u hu).mp eu.symm
  grind

theorem inc_sum (H : SimpleGraph W) (A U : Finset W) :
    ∑ x ∈ A, inc H x U = ∑ y ∈ U, inc H y A := by
  simp only [inc,card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  exact sum_congr rfl fun x _ => by simp only [H.adj_comm (u := x) (v := y)]

theorem inc_pos : 0 < inc H x U ↔ ∃ t ∈ U, H.Adj x t :=
  card_pos.trans (by simp [Finset.Nonempty])

theorem paid_pair (d : Disjoint R B) (hp : u ∈ P) (vp : v ∈ P)
    (yx : H.Adj u y) (zx : H.Adj u z)
    (ay : Opp R B u y) (az : Opp R B u z)
    (uv : Opp R B v y) (vy : H.Adj v y) :
    Pay H P R B {v,u,y,z} 2 := by
  have helper (C E : Finset W) (dj : Disjoint C E) (cu : u ∈ C)
      (cv : v ∈ C) (ey : y ∈ E) (ez : z ∈ E) :
      Pay H P C E {v,u,y,z} 2 := by
    refine ⟨∅,{y},{u},by simp,?_⟩
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨.inl (sees_self vp), fun _ => ⟨_,mem_singleton_self _,.inr vy.symm⟩,
        fun e => (disjoint_left.mp dj cv e).elim⟩
    · exact ⟨.inl (sees_self hp), fun _ => ⟨_,mem_singleton_self _,.inr yx.symm⟩,
        fun e => (disjoint_left.mp dj cu e).elim⟩
    · exact ⟨.inl ⟨_,hp,.inr yx⟩, fun c => (disjoint_left.mp dj c ey).elim,
        fun _ => ⟨_,mem_singleton_self _,.inr yx⟩⟩
    · exact ⟨.inl ⟨_,hp,.inr zx⟩, fun c => (disjoint_left.mp dj c ez).elim,
        fun _ => ⟨_,mem_singleton_self _,.inr zx⟩⟩
  have de := disjoint_left.mp d
  rcases ay with ⟨ur,yb⟩|⟨ub,yr⟩
  · exact helper R B d ur (by unfold Opp at uv; grind) yb (by unfold Opp at az; grind)
  · exact (helper B R d.symm ub (by unfold Opp at uv; grind) yr (by unfold Opp at az; grind)).flip

theorem supply_pair (d : Disjoint R B)
    (ph : P ⊆ J) (ah : A ⊆ P) (hx : x ∈ P) (nx : x ∉ A)
    (hy : Short H J P R B y) (hz : Short H J P R B z)
    (ne : y ≠ z) (xy : H.Adj x y) (xz : H.Adj x z) :
    Supply H P R B A {y,z} {x,y,z} := by
  have cnt : ({y,z} : Finset W).card = 2 := by simp [ne]
  have ay := hy.across (ph hx) xy
  have az := hz.across (ph hx) xz
  refine ⟨?_,?_,?_⟩
  · rw [inc_sum]
    exact le_trans (sum_le_card_nsmul _ _ 1 (by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact hy.inc_le (ah.trans ph) (ph hx) xy nx
      · obtain rfl := mem_singleton.mp hw
        exact hz.inc_le (ah.trans ph) (ph hx) xz nx)) (by simp [cnt])
  · rw [cnt]
    exact (paid_pair d hx hx xy xz ay az ay xy).weaken (by simp) le_rfl
  · intro v hv pos
    rw [cnt]
    obtain ⟨t,ht,e⟩ := inc_pos.mp pos
    rcases mem_insert.mp ht with rfl|ht
    · exact paid_pair d hx (ah hv) xy xz ay az (hy.across (ph (ah hv)) e) e
    · obtain rfl := mem_singleton.mp ht
      exact (paid_pair d hx (ah hv) xz xy az ay (hz.across (ph (ah hv)) e) e).weaken
        (by intro w hw; simp only [mem_insert, mem_singleton] at *; tauto) le_rfl

theorem pack_short (d : Disjoint R B) (ph : P ⊆ J)
    (ah : A ⊆ P) (ss : ∀ y ∈ S, Short H J P R B y) :
    ∃ C ⊆ A, ∃ U ⊆ S, Pool H P R B C U (U ∪ (A \ C)) U.card ∧
      ∀ v ∈ C, inc H v (S \ U) ≤ 1 := by
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    by_cases done : ∀ v ∈ A, inc H v S ≤ 1
    · exact ⟨A,Subset.rfl,∅,empty_subset _,by simpa using
        (pool_empty (H := H) (P := P) (R := R) (B := B) (A := A)),by simpa using done⟩
    push Not at done
    obtain ⟨x,hx,f⟩ := done
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp f
    obtain ⟨ys,xy⟩ := mem_filter.mp hy
    obtain ⟨zs,xz⟩ := mem_filter.mp hz
    let L : Finset W := {y,z}
    obtain ⟨C,ca,U,us,q,small⟩ := ih (A.erase x) (erase_ssubset hx)
      (S := S \ L) ((erase_subset ..).trans ah)
      (fun j hj => ss j (mem_sdiff.mp hj).1)
    have ci := ca.trans (erase_subset ..)
    have nx : x ∉ C := fun h => notMem_erase _ _ (ca h)
    have b := supply_pair d ph (ci.trans ah) (ah hx) nx (ss y ys) (ss z zs) ne xy xz
    have ls : L ⊆ S := by intro a ha; simp only [L,mem_insert,mem_singleton] at ha; grind
    have ds : Disjoint U L := disjoint_left.mpr fun _ h => (mem_sdiff.mp (us h)).2
    refine ⟨C,ci,U ∪ L,union_subset (us.trans sdiff_subset) ls,?_,?_⟩
    · refine (q.merge b.pool).weaken Subset.rfl ?_ (by rw [card_union_of_disjoint ds])
      intro w hw
      simp only [mem_union,mem_sdiff,mem_erase,mem_insert,mem_singleton,L] at *
      grind
    · intro v hv
      refine le_trans (card_le_card (filter_subset_filter _ ?_)) (small v hv)
      intro w hw
      simp only [mem_sdiff,mem_union] at hw ⊢
      tauto

end Vz.Part
end
end

section
-- VzMinimal
/-! The edge-minimal graph used in the partition domination argument. -/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}
variable {J E C : Finset W} {u v w x y z : W}

def Good (H : SimpleGraph W) (J R B : Finset W) : Prop :=
  ∀ x ∈ J, 2 ≤ inc H x J ∨ ∃ y ∈ J, H.Adj x y ∧ ¬Opp R B x y

def Spare (H : SimpleGraph W) (J R B : Finset W) (x y : W) : Prop :=
  2 ≤ inc H x (J.erase y) ∨ ∃ z ∈ J.erase y, H.Adj x z ∧ ¬Opp R B x z

def LeanGraph (H : SimpleGraph W) (J R B : Finset W) : Prop :=
  Good H J R B ∧ ∀ x ∈ J, ∀ y ∈ J, H.Adj x y →
    Spare H J R B x y → Spare H J R B y x → False

theorem inc_mono (h : U ⊆ V) : inc H x U ≤ inc H x V :=
  card_le_card (filter_subset_filter _ h)

theorem inc_two : 2 ≤ inc H x J ↔ ∃ y ∈ J, ∃ z ∈ J, y ≠ z ∧ H.Adj x y ∧ H.Adj x z := by
  rw [show 2 ≤ inc H x J ↔ 1 < inc H x J from Iff.rfl,inc,one_lt_card]
  simp only [mem_filter]
  grind

theorem neighbors (bd : inc H x J ≤ 2) (jy : y ∈ J) (jz : z ∈ J)
    (d : y ≠ z) (xy : H.Adj x y) (xz : H.Adj x z) :
    ∀ t ∈ J, H.Adj x t ↔ t = y ∨ t = z := by
  have eq : ({y,z} : Finset W) = J.filter (H.Adj x) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      exact mem_filter.mpr (by grind)
    · simpa [d] using (show (J.filter (H.Adj x)).card ≤ 2 from bd)
  intro t ht
  have h := Finset.ext_iff.mp eq t
  simpa [ht] using h.symm

theorem minimize [Fintype W] (g : Good H J R B) :
    ∃ G : SimpleGraph W, G ≤ H ∧ LeanGraph G J R B := by
  let s := {G : SimpleGraph W | G ≤ H ∧ Good G J R B}
  obtain ⟨G,⟨le,ok⟩,mi⟩ := (Set.toFinite s).exists_minimal ⟨H,le_rfl,g⟩
  refine ⟨G,le,ok,?_⟩
  intro x _ y _ e sx sy
  let F := G.deleteEdges {s(x,y)}
  have adj {a b : W} : F.Adj a b ↔
      G.Adj a b ∧ ¬ (a = x ∧ b = y ∨ a = y ∧ b = x) := by
    simp [F,SimpleGraph.deleteEdges_adj]
  have fg : F ≤ G := SimpleGraph.le_iff_adj.mpr fun _ _ h => (adj.mp h).1
  have help (a : W) (U : Finset W) (sub : U ⊆ J)
      (tr : ∀ b ∈ U, G.Adj a b → F.Adj a b)
      (h : 2 ≤ inc G a U ∨ ∃ b ∈ U, G.Adj a b ∧ ¬Opp R B a b) :
      2 ≤ inc F a J ∨ ∃ b ∈ J, F.Adj a b ∧ ¬Opp R B a b := by
    rcases h with h|⟨b,hb,ab,d⟩
    · obtain ⟨b,hb,c,hc,d,ab,ac⟩ := inc_two.mp h
      exact .inl (inc_two.mpr ⟨b,sub hb,c,sub hc,d,tr b hb ab,tr c hc ac⟩)
    · exact .inr ⟨b,sub hb,tr b hb ab,d⟩
  have gf : Good F J R B := by
    intro a ha
    by_cases ax : a = x
    · subst a
      exact help x _ (erase_subset ..) (fun b hb e' =>
        adj.mpr ⟨e',by have := e.ne; have := (mem_erase.mp hb).1; grind⟩) sx
    by_cases ay : a = y
    · subst a
      exact help y _ (erase_subset ..) (fun b hb e' =>
        adj.mpr ⟨e',by have := (mem_erase.mp hb).1; grind⟩) sy
    exact help a _ Subset.rfl (fun _ _ h => adj.mpr ⟨h,by grind⟩) (ok a ha)
  have gf' : G ≤ F := mi (show F ∈ s from ⟨fg.trans le,gf⟩) fg
  exact (adj.mp (SimpleGraph.le_iff_adj.mp gf' x y e)).2 (.inl ⟨rfl,rfl⟩)

def HasLeaf (H : SimpleGraph W) (J : Finset W) (x : W) : Prop :=
  ∃ y ∈ J, H.Adj x y ∧ inc H y J ≤ 1

def high (H : SimpleGraph W) (J : Finset W) : Finset W :=
  J.filter fun x => 3 ≤ inc H x J ∨ (2 ≤ inc H x J ∧ HasLeaf H J x)

theorem high_sub : high H J ⊆ J := filter_subset .. 

theorem high_two (h : x ∈ high H J) : 2 ≤ inc H x J :=
  (mem_filter.mp h).2.elim (fun t => by omega) And.left

theorem low_two (hx : x ∈ J) (l : x ∉ high H J) : inc H x J ≤ 2 :=
  le_of_not_gt fun h => l (mem_filter.mpr ⟨hx,.inl h⟩)

theorem low_next (hx : x ∈ J) (l : x ∉ high H J) (dx : 2 ≤ inc H x J)
    (hy : y ∈ J) (e : H.Adj x y) : 2 ≤ inc H y J :=
  le_of_not_gt fun h => l (mem_filter.mpr ⟨hx,.inr ⟨dx,y,hy,e,by omega⟩⟩)

theorem leaf_ok (g : Good H J R B) (hx : x ∈ J) (d : inc H x J ≤ 1)
    (hy : y ∈ J) (e : H.Adj x y) : ¬ Opp R B x y := by
  rcases g x hx with f|⟨z,hz,xz,op⟩
  · omega
  have : y = z := card_le_one_iff.mp d (mem_filter.mpr ⟨hy,e⟩) (mem_filter.mpr ⟨hz,xz⟩)
  exact this.symm ▸ op

theorem high_spare (g : Good H J R B) (hx : x ∈ high H J)
    (dy : 2 ≤ inc H y J) : Spare H J R B x y := by
  rcases (mem_filter.mp hx).2 with d|⟨_,z,hz,xz,dz⟩
  · left
    unfold inc at *
    rw [filter_erase]
    by_cases h : y ∈ J.filter (H.Adj x)
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  · have ne : z ≠ y := by rintro rfl; omega
    exact .inr ⟨z,mem_erase.mpr ⟨ne,hz⟩,xz,
      fun o => leaf_ok g hz dz (high_sub hx) xz.symm o.symm⟩

theorem LeanGraph.indep (g : LeanGraph H J R B) : Indep H (high H J) := by
  intro x hx y hy e
  exact g.2 x (high_sub hx) y (high_sub hy) e (high_spare g.1 hx (high_two hy))
    (high_spare g.1 hy (high_two hx))

theorem LeanGraph.short (g : LeanGraph H J R B) (hx : x ∈ J)
    (l : x ∉ high H J) (dx : 2 ≤ inc H x J)
    (p : ∀ y ∈ J, H.Adj x y → y ∈ high H J) : Short H J (high H J) R B x := by
  obtain ⟨u,hu,v,hv,ne,xu,xv⟩ := inc_two.mp dx
  have pu := p u hu xu
  have pv := p v hv xv
  refine ⟨u,pu,v,pv,ne,neighbors (low_two hx l) hu hv ne xu xv,?_,?_⟩
  · by_contra h
    exact g.2 v hv x hx xv.symm (high_spare g.1 pv dx)
      (.inr ⟨u,mem_erase.mpr ⟨ne,hu⟩,xu,fun o => h o.symm⟩)
  · by_contra h
    exact g.2 u hu x hx xu.symm (high_spare g.1 pu dx)
      (.inr ⟨v,mem_erase.mpr ⟨ne.symm,hv⟩,xv,fun o => h o.symm⟩)

end Vz.Part
end
end

section
-- VzSmooth
/-! Removing three internal vertices of a path, and lifting all three covers. -/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}
variable {J E C : Finset W} {u v w x y z : W}

theorem other_neighbor (h : 2 ≤ inc H x J) (u : W) :
    ∃ t ∈ J, H.Adj x t ∧ t ≠ u := by
  obtain ⟨y,hy,z,hz,ne,xy,xz⟩ := inc_two.mp h
  by_cases e : y = u
  · subst u; exact ⟨z,hz,xz,ne.symm⟩
  · exact ⟨y,hy,xy,e⟩

structure Strip (H : SimpleGraph W) (J : Finset W) (u x y z v : W) : Prop where
  ju : u ∈ J \ {x,y,z}
  jv : v ∈ J \ {x,y,z}
  jx : x ∈ J
  jy : y ∈ J
  jz : z ∈ J
  nx : x ≠ z
  ux : H.Adj u x
  xy : H.Adj x y
  yz : H.Adj y z
  zv : H.Adj z v
  du : 2 ≤ inc H u J
  dv : 2 ≤ inc H v J
  out : ∀ a ∈ J \ {x,y,z}, ∀ b ∈ J, H.Adj a b →
    b ∈ J \ {x,y,z} ∨ (a = u ∧ b = x) ∨ (a = v ∧ b = z)

def ClosedPaths (H : SimpleGraph W) (J : Finset W) : Prop :=
  ∀ u x y z v, Strip H J u x y z v → u = v ∨ H.Adj u v

theorem Strip.good (s : Strip H J u x y z v) (g : Good H J R B)
    (n : u ≠ v) (na : ¬H.Adj u v) :
    Good (H ⊔ SimpleGraph.edge u v) (J \ {x,y,z}) R B := by
  let G := H ⊔ SimpleGraph.edge u v
  have uv : G.Adj u v := Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,n⟩)
  intro a ha
  by_cases hu : a = u
  · subst a
    obtain ⟨t,ht,ut,nt⟩ := other_neighbor s.du x
    have jt : t ∈ J \ {x,y,z} := (s.out u s.ju t ht ut).resolve_right (by grind)
    exact .inl (inc_two.mpr ⟨v,s.jv,t,jt,by rintro rfl; contradiction,uv,.inl ut⟩)
  by_cases hv : a = v
  · subst a
    obtain ⟨t,ht,vt,nt⟩ := other_neighbor s.dv z
    have jt : t ∈ J \ {x,y,z} := (s.out v s.jv t ht vt).resolve_right (by grind)
    exact .inl (inc_two.mpr ⟨u,s.ju,t,jt,by rintro rfl; exact na vt.symm,uv.symm,.inl vt⟩)
  have keep (b) (hb : b ∈ J) (e : H.Adj a b) :=
    (s.out a ha b hb e).resolve_right (by grind)
  rcases g a (mem_sdiff.mp ha).1 with d|⟨b,hb,ab,op⟩
  · obtain ⟨b,hb,c,hc,ne,ab,ac⟩ := inc_two.mp d
    exact .inl (inc_two.mpr ⟨b,keep b hb ab,c,keep c hc ac,ne,.inl ab,.inl ac⟩)
  · exact .inr ⟨b,keep b hb ab,.inl ab,op⟩

theorem Strip.lift (s : Strip H J u x y z v) (C : Finset W) :
    ∃ a : W, ∀ w ∈ J,
      (w ∈ J \ {x,y,z} → Sees (H ⊔ SimpleGraph.edge u v) C w) →
        Sees H (insert a C) w := by
  let a := if v ∈ C then x else if u ∈ C then z else y
  refine ⟨a,?_⟩
  intro w hw h
  have sel {t} (m : t ∈ C) (e : H.Adj t w) : Sees H (insert a C) w :=
    ⟨t,mem_insert_of_mem m,.inr e⟩
  have here (e : Near H a w) : Sees H (insert a C) w :=
    ⟨a,mem_insert_self ..,e⟩
  by_cases h' : w ∈ ({x,y,z} : Finset W)
  · simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl|rfl
    · by_cases mv : v ∈ C
      · exact here (.inl (by simp [a,mv]))
      by_cases mu : u ∈ C
      · exact sel mu s.ux
      exact here (.inr (by simpa [a,mv,mu] using s.xy.symm))
    · apply here
      unfold a
      split
      · exact .inr s.xy
      split
      · exact .inr s.yz.symm
      · exact .inl rfl
    · by_cases mv : v ∈ C
      · exact sel mv s.zv.symm
      by_cases mu : u ∈ C
      · exact here (.inl (by simp [a,mv,mu]))
      exact here (.inr (by simpa [a,mv,mu] using s.yz))
  obtain ⟨t,mt,eq|adj⟩ := h (mem_sdiff.mpr ⟨hw,h'⟩)
  · exact ⟨t,mem_insert_of_mem mt,.inl eq⟩
  rcases (SimpleGraph.sup_adj ..).mp adj with e|e
  · exact sel mt e
  rcases ((SimpleGraph.edge_adj ..).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases mw : w ∈ C
    · exact sees_self (mem_insert_of_mem mw)
    exact here (.inr (by simpa [a,mw,mt] using s.zv))
  · exact here (.inr (by simpa [a,mt] using s.ux.symm))

theorem Strip.expand (s : Strip H J u x y z v)
    (h : Pay (H ⊔ SimpleGraph.edge u v) ∅ R B (J \ {x,y,z}) (J \ {x,y,z}).card) :
    Pay H ∅ R B J J.card := by
  obtain ⟨D,X,Y,bd,wit⟩ := h
  obtain ⟨a,ha⟩ := s.lift D
  obtain ⟨b,hb⟩ := s.lift X
  obtain ⟨c,hc⟩ := s.lift Y
  refine ⟨insert a D,insert b X,insert c Y,?_,?_⟩
  · have sub : ({x,y,z} : Finset W) ⊆ J := by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact s.jx
      · exact s.jy
      · exact s.jz
    have e := card_sdiff_add_card_eq_card sub
    have k : ({x,y,z} : Finset W).card = 3 := by simp [s.nx,s.xy.ne,s.yz.ne]
    rw [k] at e
    have := card_insert_le a D
    have := card_insert_le b X
    have := card_insert_le c Y
    omega
  intro w hw
  exact ⟨.inr (ha w hw fun m => (wit w m).1.resolve_left (by simp [Sees])),
    fun r => hb w hw fun m => (wit w m).2.1 r,fun r => hc w hw fun m => (wit w m).2.2 r⟩

theorem Pay.up {G : SimpleGraph W} (h : Pay G ∅ R B J J.card) (le : G ≤ H) :
    Pay H ∅ R B J J.card := by
  obtain ⟨D,X,Y,bd,wit⟩ := h
  have tr {C : Finset W} {v} (p : Sees G C v) : Sees H C v := by
    obtain ⟨a,ha,e⟩ := p
    exact ⟨a,ha,e.imp_right (SimpleGraph.le_iff_adj.mp le _ _)⟩
  refine ⟨D,X,Y,bd,?_⟩
  intro w hw
  obtain ⟨t,r,b⟩ := wit w hw
  exact ⟨t.imp tr tr,fun a => tr (r a),fun a => tr (b a)⟩

theorem reduce_paths [Fintype W] (ok : Good H J R B)
    (f : ∀ (G : SimpleGraph W) (V : Finset W), LeanGraph G V R B → ClosedPaths G V →
      Pay G ∅ R B V V.card) : Pay H ∅ R B J J.card := by
  induction J using Finset.strongInductionOn generalizing H with
  | _ J ih =>
    obtain ⟨G,le,g⟩ := minimize ok
    apply Pay.up _ le
    by_cases cl : ClosedPaths G J
    · exact f G J g cl
    unfold ClosedPaths at cl
    push Not at cl
    obtain ⟨u,x,y,z,v,s,ne,na⟩ := cl
    have lt : J \ {x,y,z} ⊂ J := ⟨sdiff_subset,fun sub =>
      (mem_sdiff.mp (sub s.jx)).2 (mem_insert_self ..)⟩
    exact s.expand (ih _ lt (s.good g.1 ne na))

end Vz.Part
end
end

section
-- VzCycles
/-! Exact local covers for cycles of length four and five. -/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}
variable {J E C : Finset W} {u v w x y z : W}

def Colours (H : SimpleGraph W) (R B S : Finset W) (m : ℕ) : Prop :=
  ∃ X Y : Finset W, X.card + Y.card ≤ m ∧
    ∀ w ∈ S, (w ∈ R → Sees H X w) ∧ (w ∈ B → Sees H Y w)

theorem Colours.flip {m : ℕ} (c : Colours H R B S m) :
    Colours H B R S m := by
  obtain ⟨X,Y,le,h⟩ := c
  exact ⟨Y,X,by omega,fun w hw => (h w hw).symm⟩

theorem Colours.add {n m : ℕ} (c : Colours H R B S m)
    (D : Finset W) (le : D.card + m ≤ n) (h : ∀ x ∈ S, Sees H P x ∨ Sees H D x) :
    Pay H P R B S n := by
  obtain ⟨X,Y,k,p⟩ := c
  exact ⟨D,X,Y,by omega,fun w hw => ⟨h w hw,p w hw⟩⟩

theorem two_centres (h : ∀ a ∈ S, Near H x a ∨ Near H y a) :
    Cov H {x,y} S := by
  intro a ha
  exact (h a ha).elim (fun e => ⟨x,mem_insert_self ..,e⟩)
    (fun e => ⟨y,mem_insert_of_mem (mem_singleton_self _),e⟩)

theorem Colours.pay {m : ℕ} (c : Colours H R B S m)
    (h : ∀ a ∈ S, Near H x a ∨ Near H y a) :
    Pay H P R B S (if x ∈ P then m+1 else m+2) := by
  split
  next xp =>
    refine c.add {y} (by simp [Nat.add_comm]) ?_
    intro a ha
    exact (h a ha).imp (fun e => ⟨x,xp,e⟩) (fun e => ⟨y,mem_singleton_self y,e⟩)
  next =>
    exact c.add {x,y} (by have := card_le_two (a := x) (b := y); omega)
      fun a ha => .inr (two_centres h a ha)

theorem four_centres (ux : H.Adj u x) (y : W) (zu : H.Adj z u) :
    ∀ a ∈ ({u,x,y,z} : Finset W), Near H u a ∨ Near H y a := by
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact .inl near_self
  · exact .inl (.inr ux)
  · exact .inr near_self
  · exact .inl (.inr zu.symm)

theorem four_single (ux : H.Adj u x) (xy : H.Adj x y) (yz : H.Adj y z)
    (zu : H.Adj z u) (ns : ¬ ({u,x,y,z} : Finset W) ⊆ R) :
    ∃ t : W, ∀ a ∈ ({u,x,y,z} : Finset W), a ∈ R → Sees H {t} a := by
  have ux' := ux.symm
  have xy' := xy.symm
  have yz' := yz.symm
  have zu' := zu.symm
  have h : u ∉ R ∨ x ∉ R ∨ y ∉ R ∨ z ∉ R := by
    by_contra! h
    exact ns (by intro t ht; simp only [mem_insert,mem_singleton] at ht; grind)
  rcases h with h|h|h|h
  · refine ⟨y, fun a ha hr => ⟨_,mem_singleton_self _,?_⟩⟩
    simp only [mem_insert,mem_singleton] at ha
    unfold Near
    grind
  · refine ⟨z, fun a ha hr => ⟨_,mem_singleton_self _,?_⟩⟩
    simp only [mem_insert,mem_singleton] at ha
    unfold Near
    grind
  · refine ⟨u, fun a ha hr => ⟨_,mem_singleton_self _,?_⟩⟩
    simp only [mem_insert,mem_singleton] at ha
    unfold Near
    grind
  · refine ⟨x, fun a ha hr => ⟨_,mem_singleton_self _,?_⟩⟩
    simp only [mem_insert,mem_singleton] at ha
    unfold Near
    grind

theorem four_pay (d : Disjoint R B) (ux : H.Adj u x) (xy : H.Adj x y)
    (yz : H.Adj y z) (zu : H.Adj z u) :
    Pay H P R B {u,x,y,z} (if u ∈ P then 3 else 4) := by
  have h := four_centres ux y zu
  suffices c : Colours H R B {u,x,y,z} 2 from c.pay h
  by_cases rs : ({u,x,y,z} : Finset W) ⊆ R
  · exact ⟨{u,y},∅,by simpa using (card_le_two (a := u) (b := y)),fun a ha =>
      ⟨fun _ => two_centres h a ha,fun b => (disjoint_left.mp d (rs ha) b).elim⟩⟩
  by_cases bs : ({u,x,y,z} : Finset W) ⊆ B
  · exact ⟨∅,{u,y},by simpa using (card_le_two (a := u) (b := y)),fun a ha =>
      ⟨fun r => (disjoint_left.mp d r (bs ha)).elim,fun _ => two_centres h a ha⟩⟩
  obtain ⟨i,r⟩ := four_single ux xy yz zu rs
  obtain ⟨j,b⟩ := four_single ux xy yz zu bs
  exact ⟨{i},{j},by simp,fun a ha => ⟨r a ha,b a ha⟩⟩

theorem five_centres (ux : H.Adj u x) (yz : H.Adj y z) (uv : H.Adj u v) :
    ∀ a ∈ ({u,x,y,z,v} : Finset W), Near H u a ∨ Near H y a := by
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact .inl near_self
  · exact .inl (.inr ux)
  · exact .inr near_self
  · exact .inr (.inr yz)
  · exact .inl (.inr uv)

theorem five_easy (ux : H.Adj u x) (xy : H.Adj x y) (yz : H.Adj y z)
    (_zv : H.Adj z v) (uv : H.Adj u v) (h : u ∉ R ∧ v ∉ R) :
    Colours H R B {u,x,y,z,v} 3 := by
  refine ⟨{y},{u,y},by have := card_le_two (a := u) (b := y); simp only [card_singleton]; omega,?_⟩
  intro a ha
  refine ⟨fun r => ⟨_,mem_singleton_self _,?_⟩,fun _ => two_centres (five_centres ux yz uv) a ha⟩
  have := xy.symm
  simp only [mem_insert,mem_singleton] at ha
  unfold Near
  grind

theorem five_aux (ux : H.Adj u x) (xy : H.Adj x y) (yz : H.Adj y z)
    (zv : H.Adj z v) (uv : H.Adj u v) (op : ¬Opp R B u v) (d : Disjoint R B) :
    Colours H R B {u,x,y,z,v} 3 := by
  have h : (u ∉ R ∧ v ∉ R) ∨ (u ∉ B ∧ v ∉ B) := by
    have := disjoint_left.mp d
    unfold Opp at op
    grind
  exact h.elim (five_easy ux xy yz zv uv) (fun k => (five_easy ux xy yz zv uv k).flip)

theorem five_colours (d : Disjoint R B) (ux : H.Adj u x) (xy : H.Adj x y)
    (yz : H.Adj y z) (zv : H.Adj z v) (uv : H.Adj u v) :
    Colours H R B {u,x,y,z,v} 3 := by
  by_cases a : Opp R B u v
  · by_cases b : Opp R B x u
    · by_cases c : Opp R B y x
      · by_cases e : Opp R B z y
        · have f : ¬ Opp R B v z := by
            have := disjoint_left.mp d
            unfold Opp at *
            grind
          rw [show ({u,x,y,z,v} : Finset W) = {v,u,x,y,z} by ext; simp; tauto]
          exact five_aux uv.symm ux xy yz zv.symm f d
        · rw [show ({u,x,y,z,v} : Finset W) = {z,v,u,x,y} by ext; simp; tauto]
          exact five_aux zv uv.symm ux xy yz.symm e d
      · rw [show ({u,x,y,z,v} : Finset W) = {y,z,v,u,x} by ext; simp; tauto]
        exact five_aux yz zv uv.symm ux xy.symm c d
    · rw [show ({u,x,y,z,v} : Finset W) = {x,y,z,v,u} by ext; simp; tauto]
      exact five_aux xy yz zv uv.symm ux.symm b d
  · exact five_aux ux xy yz zv uv a d

theorem five_pay (d : Disjoint R B) (ux : H.Adj u x) (xy : H.Adj x y)
    (yz : H.Adj y z) (zv : H.Adj z v) (uv : H.Adj u v) :
    Pay H P R B {u,x,y,z,v} (if u ∈ P ∨ v ∈ P then 4 else 5) := by
  have c := five_colours d ux xy yz zv uv
  by_cases vp : v ∈ P
  · have h : ∀ a ∈ ({u,x,y,z,v} : Finset W), Near H v a ∨ Near H y a := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      have := xy.symm
      have := uv.symm
      have := zv.symm
      unfold Near
      grind
    simpa [vp] using c.pay (P := P) h
  · simpa [vp] using c.pay (P := P) (five_centres ux yz uv)

end Vz.Part
end
end

section
-- VzPieces
/-! Local pieces. A leaf also takes care of the demand of its neighbour. -/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}
variable {J E C : Finset W} {u v w x y z : W}

def Piece (H : SimpleGraph W) (J R B C E : Finset W) : Prop :=
  ∃ U ⊆ E, U.Nonempty ∧ ∃ T : Finset W, U ⊆ T ∧
    (∀ a ∈ U, ∀ b ∈ J, H.Adj a b →
      b ∈ U ∨ (b ∈ high H J ∧ (inc H a J ≤ 1 → b ∈ T))) ∧
    Supply H (high H J) R B C U T

theorem whole (c : C ⊆ high H J)
    (sub : T \ high H J ⊆ E) (ne : (T \ high H J).Nonempty)
    (paid : Pay H (high H J) R B T (T \ high H J).card)
    (cl : ∀ a ∈ T \ high H J, ∀ b ∈ J, H.Adj a b → b ∈ T)
    (edge : ∃ t p q : W, ∀ a ∈ T \ high H J, ∀ b ∈ high H J,
      H.Adj a b → b = t ∧ (a = p ∨ a = q)) :
    Piece H J R B C E := by
  let U := T \ high H J
  refine ⟨U,sub,ne,T,sdiff_subset,?_,?_,paid,?_⟩
  · intro a ha b hb ab
    have bt := cl a ha b hb ab
    by_cases bh : b ∈ high H J
    · exact .inr ⟨bh,fun _ => bt⟩
    · exact .inl (mem_sdiff.mpr ⟨bt,bh⟩)
  · obtain ⟨t,p,q,h⟩ := edge
    have outside (b) (hb : b ∈ C) (nt : b ≠ t) : inc H b U = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨a,ha,e⟩ := inc_pos.mp pos
      exact nt (h a ha b (c hb) e.symm).1
    by_cases tc : t ∈ C
    · rw [sum_eq_single_of_mem t tc outside]
      refine le_trans (card_le_card ?_) (card_le_two (a := p) (b := q))
      intro a ha
      obtain ⟨hu,e⟩ := mem_filter.mp ha
      simpa only [mem_insert,mem_singleton] using (h a hu t (c tc) e.symm).2
    · rw [sum_eq_zero (fun b hb => outside b hb (by rintro rfl; contradiction))]
      exact Nat.zero_le _
  · intro b hb f
    obtain ⟨a,ha,e⟩ := inc_pos.mp f
    rw [insert_eq_of_mem (cl a ha b (high_sub (c hb)) e.symm)]
    exact paid

theorem leaf_pay (d : Disjoint R B) (e : H.Adj x y) (op : ¬Opp R B x y) :
    Pay H P R B {x,y} (if y ∈ P then 1 else 2) := by
  have all : ∀ a ∈ ({x,y} : Finset W), Near H y a := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    exact ha.elim (fun h => h.symm ▸ (.inr e.symm : Near H y x)) (fun h => .inl h.symm)
  have helper {S T : Finset W} (ns : x ∉ T ∧ y ∉ T) :
      Pay H P S T {x,y} (if y ∈ P then 1 else 2) := by
    have co : Colours H S T {x,y} 1 := by
      refine ⟨{y},∅,by simp,?_⟩
      intro a ha
      refine ⟨fun _ => ⟨_,mem_singleton_self _,all a ha⟩,?_⟩
      simp only [mem_insert,mem_singleton] at ha
      grind
    split
    next h => exact co.add ∅ (by simp) fun a ha => .inl ⟨y,h,all a ha⟩
    next => exact co.add {y} (by simp) fun a ha => .inr ⟨_,mem_singleton_self _,all a ha⟩
  have r : (x ∉ R ∧ y ∉ R) ∨ (x ∉ B ∧ y ∉ B) := by
    have := disjoint_left.mp d
    unfold Opp at op
    grind
  exact r.elim (fun h => (helper h).flip) (fun h => helper h)

theorem leaf_piece (d : Disjoint R B) (g : Good H J R B)
    (c : C ⊆ high H J) (hx : x ∈ E) (jx : x ∈ J) (dx : inc H x J ≤ 1)
    (closed : ∀ a ∈ E, ∀ b ∈ J, H.Adj a b → b ∈ high H J ∨ b ∈ E) :
    Piece H J R B C E := by
  rcases g x jx with dd|⟨y,jy,e,op⟩
  · omega
  have lx : x ∉ high H J := fun h => by have := high_two h; omega
  have n (a : W) (ha : a ∈ ({x,y} : Finset W) \ high H J)
      (b) (hb : b ∈ J) (ab : H.Adj a b) : a = x ∧ b = y ∨ a = y ∧ b = x := by
    obtain ⟨h,lo⟩ := mem_sdiff.mp ha
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact .inl ⟨rfl,card_le_one_iff.mp dx (mem_filter.mpr ⟨hb,ab⟩) (mem_filter.mpr ⟨jy,e⟩)⟩
    · have dy : inc H a J ≤ 1 :=
        le_of_not_gt (fun h => lo (mem_filter.mpr ⟨jy,.inr ⟨h,x,jx,e.symm,dx⟩⟩))
      exact .inr ⟨rfl,card_le_one_iff.mp dy (mem_filter.mpr ⟨hb,ab⟩) (mem_filter.mpr ⟨jx,e.symm⟩)⟩
  refine whole (T := {x,y}) c ?_ ⟨x,mem_sdiff.mpr ⟨mem_insert_self ..,lx⟩⟩ ?_ ?_ ?_
  · intro a ha
    have := closed x hx y jy e
    simp only [mem_sdiff,mem_insert,mem_singleton] at ha
    grind
  · apply (leaf_pay (P := high H J) d e op).weaken Subset.rfl
    by_cases py : y ∈ high H J
    · rw [insert_sdiff_of_notMem _ lx]
      simp [py]
    · have t : ({x,y} : Finset W) \ high H J = {x,y} := by
        ext a; simp only [mem_sdiff,mem_insert,mem_singleton]; grind
      rw [t]; simp [e.ne,py]
  · intro a ha b hb ab
    have := n a ha b hb ab
    simp only [mem_insert,mem_singleton]
    grind
  · refine ⟨y,x,x,?_⟩
    intro a ha b hb ab
    have := n a ha b (high_sub hb) ab
    grind

theorem pair_pay (up : u ∈ P) (vp : v ∈ P) (ux : H.Adj u x)
    (xy : H.Adj x y) (yv : H.Adj y v) : Pay H P R B {u,x,y} 2 := by
  refine ⟨∅,{x},{x},by simp,?_⟩
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  have nx : Near H x a := by have := ux.symm; unfold Near; grind
  have hp : Sees H P a := by
    rcases ha with rfl|rfl|rfl
    · exact sees_self up
    · exact ⟨u,up,.inr ux⟩
    · exact ⟨v,vp,.inr yv.symm⟩
  exact ⟨.inl hp,fun _ => ⟨_,mem_singleton_self _,nx⟩,fun _ => ⟨_,mem_singleton_self _,nx⟩⟩

theorem pair_piece (c : C ⊆ high H J)
    (es : E ⊆ J) (lo : ∀ a ∈ E, a ∉ high H J)
    (ex : x ∈ E) (ey : y ∈ E) (up : u ∈ high H J) (vp : v ∈ high H J)
    (ux : H.Adj u x) (xy : H.Adj x y) (yv : H.Adj y v) :
    Piece H J R B C E := by
  have xp := lo x ex
  have yp := lo y ey
  have nx := neighbors (low_two (es ex) xp) (high_sub up) (es ey)
    (by rintro rfl; contradiction) ux.symm xy
  have ny := neighbors (low_two (es ey) yp) (high_sub vp) (es ex)
    (by rintro rfl; contradiction) yv xy.symm
  have cost : ({x,y} : Finset W).card = 2 := by simp [xy.ne]
  have f := pair_pay (R := R) (B := B) up vp ux xy yv
  have g := pair_pay (R := R) (B := B) vp up yv.symm xy.symm ux.symm
  refine ⟨{x,y},?_,⟨x,mem_insert_self ..⟩,{x,y},Subset.rfl,?_,?_,?_,?_⟩
  · intro a ha; simp only [mem_insert,mem_singleton] at ha; grind
  · intro a ha b hb ab
    simp only [mem_insert,mem_singleton] at ha ⊢
    rcases ha with rfl|rfl
    · have d := inc_two.mpr ⟨u,high_sub up,y,es ey,by rintro rfl; contradiction,ux.symm,xy⟩
      have := (nx b hb).mp ab
      grind
    · have d := inc_two.mpr ⟨v,high_sub vp,x,es ex,by rintro rfl; contradiction,yv,xy.symm⟩
      have := (ny b hb).mp ab
      grind
  · rw [inc_sum]
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) (by simp [cost])
    intro a ha
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨ic,ai⟩ := mem_filter.mp hi
    obtain ⟨jc,aj⟩ := mem_filter.mp hj
    have ip := c ic
    have jp := c jc
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · have := (nx i (high_sub ip)).mp ai
      have := (nx j (high_sub jp)).mp aj
      grind
    · have := (ny i (high_sub ip)).mp ai
      have := (ny j (high_sub jp)).mp aj
      grind
  · rw [cost]; exact f.weaken (subset_insert ..) le_rfl
  · intro a ha h
    obtain ⟨b,hb,e⟩ := inc_pos.mp h
    rw [cost]
    have ap := c ha
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl
    · have au := ((nx a (high_sub ap)).mp e.symm).resolve_right (by rintro rfl; contradiction)
      rw [au]; exact f
    · have av := ((ny a (high_sub ap)).mp e.symm).resolve_right (by rintro rfl; contradiction)
      rw [av]
      exact g.weaken (by intro t ht; simp only [mem_insert,mem_singleton] at ht ⊢; tauto) le_rfl

end Vz.Part
end
end

section
-- VzRings
/-! Three consecutive ordinary vertices force an entire short cycle. -/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}
variable {J E C : Finset W} {u v w x y z : W}

theorem triangle_piece (c : C ⊆ high H J)
    (es : E ⊆ J) (lo : ∀ a ∈ E, a ∉ high H J)
    (ex : x ∈ E) (ey : y ∈ E) (ez : z ∈ E)
    (xy : H.Adj x y) (yz : H.Adj y z) (zx : H.Adj z x) :
    Piece H J R B C E := by
  let T : Finset W := {x,y,z}
  have te : T ⊆ E := by
    intro a ha; simp only [T,mem_insert,mem_singleton] at ha; grind
  have td : T \ high H J = T := by
    ext a
    exact mem_sdiff.trans ⟨And.left,fun h => ⟨h,lo a (te h)⟩⟩
  have cl : ∀ a ∈ T, ∀ b ∈ J, H.Adj a b → b ∈ T := by
    intro a ha b hb ab
    have d := low_two (es (te ha)) (lo a (te ha))
    simp only [T,mem_insert,mem_singleton] at ha ⊢
    rcases ha with rfl|rfl|rfl
    · have := (neighbors d (es ey) (es ez) yz.ne xy zx.symm b hb).mp ab
      grind
    · have := (neighbors d (es ex) (es ez) zx.ne.symm xy.symm yz b hb).mp ab
      grind
    · have := (neighbors d (es ex) (es ey) xy.ne zx yz.symm b hb).mp ab
      grind
  refine whole (T := T) c (by rw [td]; exact te) ?_ ?_ (by rw [td]; exact cl) ?_
  · rw [td]; exact ⟨x,mem_insert_self ..⟩
  · rw [td]
    have pa : Cov H {y} T := by
      intro a ha
      refine ⟨_,mem_singleton_self _,?_⟩
      have := xy.symm
      simp only [T,mem_insert,mem_singleton] at ha
      unfold Near
      grind
    exact ⟨{y},{y},{y},by simp [T,xy.ne,yz.ne,zx.ne.symm],fun a ha =>
      ⟨.inr (pa a ha),fun _ => pa a ha,fun _ => pa a ha⟩⟩
  · refine ⟨x,x,x,?_⟩
    rw [td]
    intro a ha b hb ab
    exact (lo b (te (cl a ha b (high_sub hb) ab)) hb).elim

theorem Strip.ring_cost (s : Strip H J u x y z v)
    (cl : ClosedPaths H J) (d : Disjoint R B)
    (ind : Indep H P) (lx : x ∉ P) (ly : y ∉ P) (lz : z ∉ P) :
    Pay H P R B {u,v,x,y,z} (({u,v,x,y,z} : Finset W) \ P).card := by
  have core : ({x,y,z} : Finset W) \ P = {x,y,z} := by
    ext a; simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  have cost : ({x,y,z} : Finset W).card = 3 := by simp [s.nx,s.xy.ne,s.yz.ne]
  have ou := (mem_sdiff.mp s.ju).2
  have ov := (mem_sdiff.mp s.jv).2
  rcases cl _ _ _ _ _ s with rfl|uv
  · have a := four_pay (P := P) d s.ux s.xy s.yz s.zv
    rw [insert_idem]
    by_cases h : u ∈ P
    · rw [insert_sdiff_of_mem _ h,core,cost]; simpa [h] using a
    · rw [insert_sdiff_of_notMem _ h,core,card_insert_of_notMem ou,cost]; simpa [h] using a
  · have a := five_pay (P := P) d s.ux s.xy s.yz s.zv uv
    rw [show ({u,x,y,z,v} : Finset W) = {u,v,x,y,z} by ext; simp; tauto] at a
    by_cases h : u ∈ P
    · have k : v ∉ P := fun hv => ind u h v hv uv
      rw [insert_sdiff_of_mem _ h,insert_sdiff_of_notMem _ k,core,card_insert_of_notMem ov,cost]
      simpa [h] using a
    · by_cases k : v ∈ P
      · rw [insert_sdiff_of_notMem _ h,insert_sdiff_of_mem _ k,core,card_insert_of_notMem ou,cost]
        simpa [k] using a
      · have t : u ∉ ({v,x,y,z} : Finset W) := fun m =>
          ou ((mem_insert.mp m).resolve_left uv.ne)
        rw [insert_sdiff_of_notMem _ h,insert_sdiff_of_notMem _ k,core,card_insert_of_notMem t,
          card_insert_of_notMem ov,cost]
        simpa [h,k] using a

theorem Strip.ring_end (s : Strip H J u x y z v) (cl : ClosedPaths H J)
    (a) (ha : a ∈ ({u,v,x,y,z} : Finset W) \ high H J)
    (b) (hb : b ∈ J) (ab : H.Adj a b) :
    b ∈ ({u,v,x,y,z} : Finset W) ∧
      (b ∉ ({x,y,z} : Finset W) →
        (b = u ∧ (a = x ∨ a = v)) ∨ (b = v ∧ (a = z ∨ a = u))) := by
  obtain ⟨at',la⟩ := mem_sdiff.mp ha
  have ou := (mem_sdiff.mp s.ju).2
  have ov := (mem_sdiff.mp s.jv).2
  have ju := (mem_sdiff.mp s.ju).1
  have jv := (mem_sdiff.mp s.jv).1
  simp only [mem_insert,mem_singleton] at ou ov
  rcases mem_insert.mp at' with rfl|at'
  · rcases cl _ _ _ _ _ s with rfl|uv
    · have := (neighbors (low_two ju la) s.jx s.jz s.nx s.ux s.zv.symm b hb).mp ab
      simp only [mem_insert,mem_singleton]
      grind
    · have := (neighbors (low_two ju la) s.jx jv (by grind) s.ux uv b hb).mp ab
      simp only [mem_insert,mem_singleton]
      grind
  rcases mem_insert.mp at' with rfl|at'
  · rcases cl _ _ _ _ _ s with h|uv
    · subst u
      have := (neighbors (low_two jv la) s.jx s.jz s.nx s.ux s.zv.symm b hb).mp ab
      simp only [mem_insert,mem_singleton]
      grind
    · have := (neighbors (low_two jv la) s.jz ju (by grind) s.zv.symm uv.symm b hb).mp ab
      simp only [mem_insert,mem_singleton]
      grind
  by_cases t : b ∈ ({x,y,z} : Finset W)
  · exact ⟨mem_insert_of_mem (mem_insert_of_mem t),fun h => (h t).elim⟩
  have h := (s.out b (mem_sdiff.mpr ⟨hb,t⟩) a (by
    have := s.jx; have := s.jy; have := s.jz
    simp only [mem_insert,mem_singleton] at at'
    grind) ab.symm).resolve_left fun f => (mem_sdiff.mp f).2 at'
  simp only [mem_insert,mem_singleton]
  grind

theorem Strip.piece (s : Strip H J u x y z v) (cl : ClosedPaths H J)
    (g : LeanGraph H J R B) (d : Disjoint R B) (c : C ⊆ high H J)
    (lo : ∀ a ∈ E, a ∉ high H J)
    (closed : ∀ a ∈ E, ∀ b ∈ J, H.Adj a b → b ∈ high H J ∨ b ∈ E)
    (ex : x ∈ E) (ey : y ∈ E) (ez : z ∈ E) :
    Piece H J R B C E := by
  have ju := (mem_sdiff.mp s.ju).1
  have jv := (mem_sdiff.mp s.jv).1
  have lx := lo x ex
  have ly := lo y ey
  have lz := lo z ez
  refine whole (T := {u,v,x,y,z}) c ?_ ?_ (s.ring_cost cl d g.indep lx ly lz)
    (fun a ha b hb ab => (s.ring_end cl a ha b hb ab).1) ?_
  · intro a ha
    have := closed x ex u ju s.ux.symm
    have := closed z ez v jv s.zv
    simp only [mem_sdiff,mem_insert,mem_singleton] at ha
    grind
  · exact ⟨x,mem_sdiff.mpr ⟨by simp,lx⟩⟩
  · have h (a) (ha : a ∈ ({u,v,x,y,z} : Finset W) \ high H J)
        (b) (hb : b ∈ high H J) (ab : H.Adj a b) :=
      (s.ring_end cl a ha b (high_sub hb) ab).2 (by
        simp only [mem_insert,mem_singleton]; grind)
    rcases cl _ _ _ _ _ s with e|uv
    · subst v
      refine ⟨u,x,z,?_⟩
      intro a ha b hb ab
      have := h a ha b hb ab
      have := ab.ne
      grind
    · by_cases up : u ∈ high H J
      · have vp : v ∉ high H J := fun p => g.indep u up v p uv
        refine ⟨u,x,v,?_⟩
        intro a ha b hb ab
        have := h a ha b hb ab
        grind
      · refine ⟨v,z,u,?_⟩
        intro a ha b hb ab
        have := h a ha b hb ab
        grind

theorem long_piece (g : LeanGraph H J R B) (d : Disjoint R B) (cl : ClosedPaths H J)
    (c : C ⊆ high H J) (es : E ⊆ J) (lo : ∀ a ∈ E, a ∉ high H J)
    (dd : ∀ a ∈ E, 2 ≤ inc H a J)
    (closed : ∀ a ∈ E, ∀ b ∈ J, H.Adj a b → b ∈ high H J ∨ b ∈ E)
    (ex : x ∈ E) (ey : y ∈ E) (ez : z ∈ E) (xz : x ≠ z)
    (xy : H.Adj x y) (yz : H.Adj y z) : Piece H J R B C E := by
  by_cases adj : H.Adj z x
  · exact triangle_piece c es lo ex ey ez xy yz adj
  obtain ⟨u,ju,xu,uy⟩ := other_neighbor (dd x ex) y
  obtain ⟨v,jv,zv,vy⟩ := other_neighbor (dd z ez) y
  have ux := xu.ne.symm
  have vz := zv.ne.symm
  have uz : u ≠ z := by rintro rfl; exact adj xu.symm
  have vx : v ≠ x := by rintro rfl; contradiction
  have str : Strip H J u x y z v := by
    refine ⟨mem_sdiff.mpr ⟨ju,by simp [ux,uy,uz]⟩,mem_sdiff.mpr ⟨jv,by simp [vx,vy,vz]⟩,
      es ex,es ey,es ez,xz,xu.symm,xy,yz,zv,low_next (es ex) (lo x ex) (dd x ex) ju xu,
      low_next (es ez) (lo z ez) (dd z ez) jv zv,?_⟩
    intro a ha b hb ab
    obtain ⟨ja,oa⟩ := mem_sdiff.mp ha
    by_cases t : b ∈ ({x,y,z} : Finset W)
    · simp only [mem_insert,mem_singleton] at t oa
      right
      rcases t with rfl|rfl|rfl
      · have := (neighbors (low_two (es ex) (lo _ ex)) ju (es ey) uy xu xy a ja).mp ab.symm
        grind
      · have := (neighbors (low_two (es ey) (lo _ ey)) (es ex) (es ez) xz xy.symm yz a ja).mp ab.symm
        grind
      · have := (neighbors (low_two (es ez) (lo _ ez)) jv (es ey) vy zv yz.symm a ja).mp ab.symm
        grind
    · exact .inl (mem_sdiff.mpr ⟨hb,t⟩)
  exact str.piece cl g d c lo closed ex ey ez

end Vz.Part
end
end

section
-- VzRegion
/-! Splitting the low vertices without choosing an ordering of components. -/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}
variable {J E C : Finset W} {u v w x y z : W}

def shorts (H : SimpleGraph W) (J R B : Finset W) :=
  (J \ high H J).filter (Short H J (high H J) R B)

theorem shorts_sub : shorts H J R B ⊆ J \ high H J := filter_subset ..

theorem Short.degree (h : Short H J (high H J) R B x) : 2 ≤ inc H x J := by
  obtain ⟨a,ha,b,hb,n,e,_⟩ := h
  exact inc_two.mpr ⟨a,high_sub ha,b,high_sub hb,n,(e _ (high_sub ha)).mpr (.inl rfl),
    (e _ (high_sub hb)).mpr (.inr rfl)⟩

theorem Short.next (h : Short H J P R B x) (jy : y ∈ J) (xy : H.Adj x y) :
    y ∈ P := by
  obtain ⟨a,ha,b,hb,_,e,_⟩ := h
  rcases (e y jy).mp xy with rfl|rfl
  · exact ha
  · exact hb

def region (H : SimpleGraph W) (J R B : Finset W) :=
  (J \ high H J) \ shorts H J R B

def Enclosed (H : SimpleGraph W) (J E : Finset W) : Prop :=
  ∀ a ∈ E, ∀ b ∈ J, H.Adj a b → b ∈ high H J ∨ b ∈ E

theorem region_closed : Enclosed H J (region H J R B) := by
  intro a ha b jb e
  by_cases bh : b ∈ high H J
  · exact .inl bh
  · obtain ⟨ja,la⟩ := mem_sdiff.mp (mem_sdiff.mp ha).1
    exact .inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨jb,bh⟩,fun t =>
      la ((mem_filter.mp t).2.next ja e.symm)⟩)

theorem take_piece (g : LeanGraph H J R B) (d : Disjoint R B) (cl : ClosedPaths H J)
    (c : C ⊆ high H J) (reg : E ⊆ region H J R B) (ne : E.Nonempty)
    (closed : Enclosed H J E) : Piece H J R B C E := by
  have el : E ⊆ J \ high H J := reg.trans sdiff_subset
  have es : E ⊆ J := el.trans sdiff_subset
  have lo (a) (ha : a ∈ E) := (mem_sdiff.mp (el ha)).2
  by_cases dd : ∀ a ∈ E, 2 ≤ inc H a J
  case neg =>
    push Not at dd
    obtain ⟨x,ex,k⟩ := dd
    exact leaf_piece d g.1 c ex (es ex) (by omega) closed
  by_cases triple : ∃ y ∈ E, 2 ≤ inc H y E
  · obtain ⟨y,ey,k⟩ := triple
    obtain ⟨x,ex,z,ez,n,yx,yz⟩ := inc_two.mp k
    exact long_piece g d cl c es lo dd closed ex ey ez n yx.symm yz
  obtain ⟨x,ex⟩ := ne
  have mate : ∃ y ∈ E, H.Adj x y := by
    by_contra! h
    refine (mem_sdiff.mp (reg ex)).2 (mem_filter.mpr ⟨el ex,g.short (es ex) (lo x ex) (dd x ex) ?_⟩)
    intro y jy xy
    exact (closed x ex y jy xy).resolve_right (fun ey => h y ey xy)
  obtain ⟨y,ey,xy⟩ := mate
  have side (a) (ea : a ∈ E) (b) (eb : b ∈ E) (ab : H.Adj a b) :
      ∃ u ∈ high H J, H.Adj a u := by
    obtain ⟨u,ju,au,nb⟩ := other_neighbor (dd a ea) b
    exact ⟨u,(closed a ea u ju au).resolve_right (fun eu =>
      triple ⟨a,ea,inc_two.mpr ⟨u,eu,b,eb,nb,au,ab⟩⟩),au⟩
  obtain ⟨u,pu,xu⟩ := side x ex y ey xy
  obtain ⟨v,pv,yv⟩ := side y ey x ex xy.symm
  exact pair_piece c es lo ex ey pu pv xu.symm xy yv

def owed (H : SimpleGraph W) (J E : Finset W) :=
  E ∪ (high H J).filter fun a => ∃ x ∈ E, H.Adj a x ∧ inc H x J ≤ 1

theorem split_region (g : LeanGraph H J R B) (d : Disjoint R B) (cl : ClosedPaths H J)
    (c : C ⊆ high H J) (reg : E ⊆ region H J R B) (closed : Enclosed H J E) :
    Pool H (high H J) R B C E (owed H J E) E.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|ne
    · simpa [owed] using
        (pool_empty (H := H) (P := high H J) (R := R) (B := B) (A := C))
    obtain ⟨U,ue,n,T,ut,out,s⟩ := take_piece g d cl c reg ne closed
    have low (x : W) (ex : x ∈ E) := (mem_sdiff.mp (mem_sdiff.mp (reg ex)).1).2
    have es : E ⊆ J := (reg.trans sdiff_subset).trans sdiff_subset
    have e' : Enclosed H J (E \ U) := by
      intro a ha b jb ab
      obtain ⟨ea,na⟩ := mem_sdiff.mp ha
      refine (closed a ea b jb ab).imp_right fun eb => mem_sdiff.mpr ⟨eb,fun ub => ?_⟩
      exact (out b ub a (es ea) ab.symm).elim na fun t => low a ea t.1
    obtain ⟨a,ua⟩ := n
    have lt : E \ U ⊂ E :=
      ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub (ue ua))).2 ua⟩
    have p := ih _ lt (sdiff_subset.trans reg) e'
    refine (p.merge s.pool).weaken (by rw [sdiff_union_of_subset ue]) ?_
      (card_sdiff_add_card_eq_card ue).le
    intro v hv
    rcases mem_union.mp hv with ev|h
    · by_cases uv : v ∈ U
      · exact mem_union_right _ (ut uv)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨ev,uv⟩))
    · obtain ⟨pv,x,ex,vx,dx⟩ := mem_filter.mp h
      by_cases ux : x ∈ U
      · exact mem_union_right _ ((out x ux v (high_sub pv) vx.symm).elim (fun u => ut u)
          fun k => k.2 dx)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨pv,x,mem_sdiff.mpr ⟨ex,ux⟩,vx,dx⟩))

theorem short_unpaired (d : Disjoint R B)
    (sub : S ⊆ shorts H J R B) : Pay H (high H J) R B S S.card := by
  have h (a) (ha : a ∈ S) : Pay H (high H J) R B {a} 1 := by
    obtain ⟨u,pu,v,_,_,e,_⟩ := (mem_filter.mp (sub ha)).2
    have hp : Sees H (high H J) a :=
      ⟨u,pu,.inr ((e _ (high_sub pu)).mpr (.inl rfl)).symm⟩
    by_cases ra : a ∈ R
    · refine ⟨∅,{a},∅,by simp,?_⟩
      intro x hx
      obtain rfl := mem_singleton.mp hx
      exact ⟨.inl hp,fun _ => sees_self (mem_singleton_self _),fun b =>
        (disjoint_left.mp d ra b).elim⟩
    · refine ⟨∅,∅,{a},by simp,?_⟩
      intro x hx
      obtain rfl := mem_singleton.mp hx
      exact ⟨.inl hp,fun r => (ra r).elim,fun _ => sees_self (mem_singleton_self _)⟩
  simpa using pay_sum S (fun a => {a}) (fun _ => 1) h

end Vz.Part
end
end

section
-- VzFull
/-!
Seager's partition inequality, in a form allowing a subset of the ambient
vertex type and two disjoint, possibly nonexhaustive demands. The argument
also handles nonisolated leaves with compatible demands.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Part
variable {W : Type} {H : SimpleGraph W} {P R B S T A U V : Finset W}
variable {J E C : Finset W} {u v w x y z : W}

def active (H : SimpleGraph W) (J : Finset W) :=
  (high H J).filter fun a => ¬HasLeaf H J a

theorem active_sub : active H J ⊆ high H J := filter_subset ..

theorem active_many (xA : x ∈ active H J) : 3 ≤ inc H x J := by
  obtain ⟨xp,f⟩ := mem_filter.mp xA
  exact (mem_filter.mp xp).2.resolve_right (fun a => f a.2)

theorem inactive_owed (xp : x ∈ high H J) (na : x ∉ active H J) :
    x ∈ owed H J (region H J R B) := by
  have f : HasLeaf H J x := by
    by_contra h
    exact na (mem_filter.mpr ⟨xp,h⟩)
  obtain ⟨y,jy,xy,dy⟩ := f
  have ly : y ∉ high H J := fun p => by have := high_two p; omega
  have ns : y ∉ shorts H J R B := by
    intro h
    have := (mem_filter.mp h).2.degree
    omega
  exact mem_union_right _ (mem_filter.mpr ⟨xp,y,mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨jy,ly⟩,ns⟩,xy,dy⟩)

theorem remaining_inc (g : LeanGraph H J R B)
    (xA : x ∈ active H J) (small : inc H x (shorts H J R B \ U) ≤ 1) :
    2 ≤ inc H x (U ∪ region H J R B) := by
  have sub : J.filter (H.Adj x) ⊆ ((U ∪ region H J R B).filter (H.Adj x)) ∪
      ((shorts H J R B \ U).filter (H.Adj x)) := by
    intro y hy
    obtain ⟨jy,xy⟩ := mem_filter.mp hy
    have ly : y ∉ high H J := fun yp => g.indep x (active_sub xA) y yp xy
    simp only [region,mem_union,mem_filter,mem_sdiff]
    tauto
  have h := (card_le_card sub).trans (card_union_le _ _)
  have := active_many xA
  unfold inc at *
  omega

theorem all_paid (g : LeanGraph H J R B) (d : Disjoint R B) (cl : ClosedPaths H J) :
    Pay H ∅ R B J J.card := by
  let P := high H J
  let A := active H J
  let S := shorts H J R B
  let E := region H J R B
  have ap : A ⊆ P := active_sub
  have pj : P ⊆ J := high_sub
  have sl : S ⊆ J \ P := shorts_sub
  obtain ⟨C,ca,U,us,p,small⟩ := pack_short (S := S) d pj ap
    (fun _ h => (mem_filter.mp h).2)
  have r : Pool H P R B C E (owed H J E) E.card :=
    split_region g d cl (ca.trans ap) Subset.rfl region_closed
  have pay := (p.merge r).finish (fun x hc => remaining_inc g (ca hc) (small x hc))
  have spare : Pay H P R B (S \ U) (S \ U).card := short_unpaired d sdiff_subset
  have cover : J ⊆ (((U ∪ (A \ C)) ∪ owed H J E) ∪ C) ∪ (S \ U) := by
    intro x jx
    by_cases xp : x ∈ P
    · by_cases xa : x ∈ A
      · simp only [mem_union,mem_sdiff]; tauto
      · have h : x ∈ owed H J E := inactive_owed xp xa
        simp only [mem_union]; tauto
    · have xl : x ∈ J \ P := mem_sdiff.mpr ⟨jx,xp⟩
      by_cases xs : x ∈ S
      · simp only [mem_union,mem_sdiff]; tauto
      · have e : x ∈ E := mem_sdiff.mpr ⟨xl,xs⟩
        have h : x ∈ owed H J E := mem_union_left _ e
        simp only [mem_union]; tauto
  obtain ⟨D,X,Y,h,k⟩ := (pay.join spare).weaken cover le_rfl
  refine ⟨P ∪ D,X,Y,?_,?_⟩
  · have e : E.card + S.card = (J \ P).card := card_sdiff_add_card_eq_card sl
    have f := card_sdiff_add_card_eq_card pj
    have i := card_sdiff_add_card_eq_card us
    have := card_union_le P D
    change D.card + X.card + Y.card ≤ U.card + E.card + (S \ U).card at h
    omega
  intro a ha
  obtain ⟨s,t⟩ := k a ha
  exact ⟨.inr (s.elim (fun v => v.mono subset_union_left) (fun v => v.mono subset_union_right)),t⟩

end Vz.Part

namespace Vz
open Vz.Part

theorem partition_full {W : Type} [Fintype W] (H : SimpleGraph W)
    (J R B : Finset W) (hr : R ⊆ J) (hb : B ⊆ J) (dis : Disjoint R B)
    (deg : ∀ v ∈ J, ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ H.Adj v x ∧ H.Adj v y) :
    ∃ D X Y : Finset W, Cov H D J ∧ Cov H X R ∧ Cov H Y B ∧
      D.card + X.card + Y.card ≤ J.card := by
  have ok : Good H J R B := fun v h => .inl (inc_two.mpr (deg v h))
  obtain ⟨D,X,Y,b,k⟩ := reduce_paths ok (fun _ _ g cl => all_paid g dis cl)
  exact ⟨D,X,Y,fun v hv => (k v hv).1.resolve_left (by simp [Sees]),
    fun v hv => (k v (hr hv)).2.1 hv,fun v hv => (k v (hb hv)).2.2 hv,b⟩

end Vz
end
end
