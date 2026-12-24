import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Base

/- Adapted from fyyyaug's JD07 proof. At most four parent rows and the
remaining pairs in B cover at most 112 points. The three balancing
children share one point, so their union has size at most 19. Together
with the 39 possible holes this leaves at least one more point. -/
noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design}

lemma Rules.room (g : F.Rules) {B T : PtSet} (hi : B ⊆ I)
    (hb : B.card ≤ 8)
    (hp : (B ∩ P).card ≤ 4) (tinyB : ∀ i ∈ B, i ∈ C → (F.r i).card = 2) (ht : T.card ≤ 19) :
    ∃ x ∈ D, x ∉ T ∧ x ∉ F.holes ∧ ∀ i ∈ B, x ∉ F.r i := by
  have v : (B.biUnion F.r).card ≤ 112 := calc
    _ ≤ ∑ i ∈ B, (F.r i).card := card_biUnion_le
    _ ≤ ∑ i ∈ B, (2 + if i ∈ P then 24 else 0 : ℕ) := by
      refine sum_le_sum fun i h => ?_
      rcases parts (hi h) with l|l
      · rw [ite_eq_left l]; exact F.bound _ l
      · rw [tinyB i h l, ite_eq_right (notP l)]
    _ ≤ 112 := by
      have hh : B.filter (fun i => i ∈ P) = B ∩ P := by ext; simp
      rw [sum_add_distrib, ← sum_filter, hh, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      omega
  obtain ⟨x,hx,n⟩ := outside (show (T ∪ (F.holes ∪ B.biUnion F.r)).card < D.card by
    have := g.few
    have u := card_union_le F.holes (B.biUnion F.r)
    have w := card_union_le T (F.holes ∪ B.biUnion F.r)
    rw [show D.card = 171 by simp [D]]
    omega)
  simp only [mem_union,mem_biUnion,not_or,not_exists,not_and] at n
  exact ⟨x,hx,n⟩
end KCSix.Design
end

noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design} {B T : PtSet}

lemma Rules.extra (g : F.Rules) (hi : B ⊆ I) (hb : B.card ≤ 8)
    (hp : (B ∩ P).card ≤ 4) (tinyB : ∀ i ∈ B, i ∈ C → (F.r i).card = 2) :
    ∃ L : PtSet, ∃ e ∈ C, ∃ m : Signal, L.card = 4 ∧ (∀ x ∈ D, 0 < m x) ∧
    ∀ l ∈ L, l ∈ C ∧ l ∉ B ∧ F.host l ∉ B ∧ (l = e ∨ lin D (F.r l) m = 0) := by
  obtain ⟨a,ha,_,na,ab⟩ := g.room hi hb hp tinyB (T:=∅) (by simp)
  obtain ⟨p,pm,ap⟩ := F.parentAt ha
  obtain ⟨q,t,h⟩ := F.hubAt pm ap
  obtain ⟨i,ki,ai⟩ := F.kidAt pm ap na
  obtain ⟨j,kj,aj⟩ := F.kidAt h.qm h.aq na
  obtain ⟨k,kk,ak⟩ := F.kidAt h.tm h.at' na
  have tiny : (F.r i ∪ F.r j ∪ F.r k).card ≤ 19 := by
    have i7 := (F.sizes (F.ki ki)).2
    have j7 := (F.sizes (F.ki kj)).2
    have k7 := (F.sizes (F.ki kk)).2
    have h1 := card_union_add_card_inter (F.r i) (F.r j)
    have h2 := card_union_add_card_inter (F.r i ∪ F.r j) (F.r k)
    have h3 := card_pos.mpr (show (F.r i ∩ F.r j).Nonempty from ⟨a,mem_inter.mpr ⟨ai,aj⟩⟩)
    have h4 := card_pos.mpr (show ((F.r i ∪ F.r j) ∩ F.r k).Nonempty from
      ⟨a,mem_inter.mpr ⟨mem_union_left _ ai,ak⟩⟩)
    omega
  obtain ⟨o,od,no',no,ob⟩ := g.room hi hb hp tinyB tiny
  simp only [mem_union,not_or] at no'
  obtain ⟨u,hu,ou⟩ := F.parentAt od
  obtain ⟨e,ke,oe⟩ := F.kidAt hu ou no
  obtain ⟨m,hm,mi,mj,mk⟩ := h.balance ki kj kk ai aj ak od no'.1.1 no'.1.2 no'.2
  have ij := distinctKid ki kj h.pq
  have ik := distinctKid ki kk h.pt
  have jk := distinctKid kj kk h.qt
  have ie : i ≠ e := fun w => no'.1.1 (w.symm ▸ oe)
  have je : j ≠ e := fun w => no'.1.2 (w.symm ▸ oe)
  have le' : k ≠ e := fun w => no'.2 (w.symm ▸ oe)
  refine ⟨{i,j,k,e},e,F.ki ke,m,by simp [ij,ik,jk,ie,je,le'],hm,?_⟩
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · exact ⟨F.ki ki,fun b => ab _ b ai,fun b => ab _ b ((F.ch _ (F.ki ki)).1 ai),.inr mi⟩
  · exact ⟨F.ki kj,fun b => ab _ b aj,fun b => ab _ b ((F.ch _ (F.ki kj)).1 aj),.inr mj⟩
  · exact ⟨F.ki kk,fun b => ab _ b ak,fun b => ab _ b ((F.ch _ (F.ki kk)).1 ak),.inr mk⟩
  · exact ⟨F.ki ke,fun b => ob _ b oe,fun b => ob _ b ((F.ch _ (F.ki ke)).1 oe),.inl rfl⟩

end KCSix.Design
end

noncomputable section
namespace KCSix.Design
open Finset
variable {F : Design} {B T : PtSet}

lemma Rules.sparse (g : F.Rules) (hi : B ⊆ I) (hb : B.card ≤ 8)
    (hp : (B ∩ P).card ≤ 4) (tinyB : ∀ i ∈ B, i ∈ C → (F.r i).card = 2)
    (cover : ∀ i ∈ B, F.piece i ⊆ T) : B.card ≤ T.card + 1 := by
  classical
  by_contra! bad
  obtain ⟨L,e,he,m,sizeL,hm,good⟩ := g.extra hi hb hp tinyB
  have ds : Disjoint B L := disjoint_left.mpr fun _ b l => (good _ l).2.1 b
  have sub : B ∪ L ⊆ I := union_subset hi (fun _ l => ci (good _ l).1)
  let K := T.image (fun x => ({x} : PtSet)) ∪ (I \ (B ∪ L)).image F.r
  have bound : K.card ≤ 170 := by
    have h := (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le (s:=T) (f:=fun x => ({x} : PtSet)))
        (card_image_le (s:=I \ (B ∪ L)) (f:=F.r)))
    apply h.trans
    have w := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint ds,sizeL,show I.card = 176 by simp [I]] at w
    omega
  have sd : D.card = 171 := by simp [D]
  obtain ⟨d,ne,hk⟩ := null_exists sd K bound
  have partZero {U : PtSet} (hu : U ⊆ T) : raw U d = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have w := hk {x} (mem_union_left _ (mem_image_of_mem (fun t => ({t} : PtSet)) (hu hx)))
    simpa only [raw,sum_singleton] using w
  have keep (i) (h : i ∈ I) (nb : i ∉ B) (nl : i ∉ L) : raw (F.r i) d = 0 :=
    hk _ (mem_union_right _ (mem_image_of_mem F.r (mem_sdiff.mpr ⟨h, by simp [nb,nl]⟩)))
  have child (i) (hc : i ∈ C) (nl : i ∉ L) : raw (F.r i) d = 0 := by
    by_cases b : i ∈ B
    · apply partZero
      simpa only [piece,ite_eq_right (notP hc)] using cover i b
    exact keep i (ci hc) b nl
  have parent (p) (hp : p ∈ P) : raw (F.r p) d = 0 := by
    by_cases b : p ∈ B
    · have v : F.gap p ⊆ T := by simpa only [piece,ite_eq_left hp] using cover p b
      have w := partZero v
      have k (i) (ki : i ∈ F.kids p) : raw (F.r i) d = 0 :=
        child i (F.ki ki) (fun l => (good _ l).2.2.1 ((hostOf ki).symm ▸ b))
      unfold raw gap at w
      rw [sum_sdiff_eq_sub (F.unionSub p), sum_biUnion (F.disjointKids p),
        show (∑ i ∈ F.kids p, ∑ x ∈ F.r i, d x) = 0 from sum_eq_zero k, sub_zero] at w
      exact w
    exact keep p (pi hp) b (fun l => notP (good _ l).1 hp)
  have total := zeroTotal F.hd (fun p h => F.sub p (pi h)) parent
  apply collide F.ok sd (mem_image_of_mem F.r (ci he)) hm ne
  intro U hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_of_mem_erase hu)
  by_cases l : j ∈ L
  · rcases (good _ l).2.2.2 with h|h
    · exact ((mem_erase.mp hu).1 (congrArg F.r h)).elim
    exact .inl h
  have w : raw (F.r j) d = 0 := (parts hj).elim (parent j) (fun h => child j h l)
  right
  change raw D d - 2 * raw (F.r j) d = 0
  rw [total,w];ring
end KCSix.Design
end
