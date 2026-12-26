import Conjectures.TriangleLogSaving.Oy01.Test2
import Conjectures.TriangleLogSaving.Oy01.Test5
namespace OY1
open F Finset F.Entry
open scoped Classical
namespace SafeQuads
lemma checked : ∀ k ∈ ({2,5} : Finset ℕ), ∀ S ∈ blocks (nodes k),
    ∃ u ∈ S, ∃ v ∈ S,
      (u.1 = F.code 2 ∨ u.1 = F.code 127 ∨ u.2 = 25) ∧
      (v.1 = F.code 11 ∨ v.1 = F.code 146 ∨ v.2 = 23) ∧
      codes S = ({word k 0,word k 1,u.1,v.1} : Finset ℕ) := by
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact checked2
  · exact checked5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma activeKeys : ∀ s ∈ keys, ∀ i ∈ pool s,
    i ∈ poolIds := by decide +kernel

def label (q : State) (n : Node) : Prop :=
  n.2 = 42 ∨ n.1 = smallCode (pick q n.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma rep {k : ℕ} {q : State} (hq : q ∈ stocks)
    (U : Finset ℕ) (hu : U ∈ B ∪ (couple k ∪ dry q)) :
    ∃ n ∈ nodes k, label q n ∧ paint n.1 = U := by
  rcases mem_union.mp hu with hu|hu
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hr,hl⟩ := mem_sdiff.mp hi
    exact ⟨(F.code i,42),List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hr),decide_eq_true hl⟩,rfl⟩)),Or.inl rfl,rfl⟩
  rcases mem_union.mp hu with hu|hu
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have two : i = 0 ∨ i = 1 := by have h : i < 2 := mem_range.mp hi; omega
    refine ⟨(word k i,42),List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl ?_))),Or.inl rfl,rfl⟩
    rcases two with rfl|rfl <;> simp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  rw [ids_eq] at hi
  obtain ⟨s,hm,rfl⟩ := mem_image.mp hi
  have hmem := List.mem_toFinset.mp hm
  have ha := activeKeys s hmem (pick q s) (pickPool hq hmem)
  refine ⟨(smallCode (pick q s),s),List.mem_append.mpr (Or.inr (List.mem_append.mpr
    (Or.inr (List.mem_map.mpr ⟨pick q s,ha,?_⟩)))),Or.inr rfl,rfl⟩
  rw [pick_color hq hm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma nextStep {q : State} {a b : Node} {m : ℕ → ℝ} (hp : ∀ x ∈ D, 0 < m x)
    (ha : label q a) (hb : label q b) (za : lin (paint a.1) m = 0)
    (zb : lin (paint b.1) m = 0) (hne : paint a.1 ≠ paint b.1) : step a b = true := by
  rw [step,Bool.and_eq_true]
  refine ⟨?_,EdgeBound.adj_ok hp za zb hne⟩
  by_cases e : a.2 = 42
  · simp [e]
  have neq : a.2 ≠ b.2 := by
    intro en
    have f := Or.resolve_left ha e
    have g := Or.resolve_left hb (fun t => e (en.trans t))
    exact hne (congrArg paint (f.trans ((congrArg (fun x => smallCode (pick q x)) en).trans g.symm)))
  simp [neq]


private lemma flipStep {x y : Node} (h : step x y = true) : step y x = true := by
  simp only [step,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h ⊢
  constructor
  · rcases h.1 with e|e
    · by_cases z : y.2 = 42
      · exact .inl z
      · exact .inr (fun a => z (a.trans e))
    · exact .inr e.symm
  · have g := h.2
    simp only [EdgeBound.adj,Bool.and_eq_true] at g ⊢
    rw [Nat.and_comm y.1 x.1,Nat.or_comm y.1 x.1]
    exact ⟨⟨g.1.2,g.1.1⟩,g.2⟩

private lemma arrange {ns : List Node} {a b c d : Node} (ha : a ∈ ns) (hb : b ∈ ns)
    (hc : c ∈ ns) (hd : d ∈ ns)
    (ab : step a b = true) (ac : step a c = true) (ad : step a d = true)
    (bc : step b c = true) (bd : step b d = true) (cd : step c d = true) :
    ∃ x ∈ ns, ∃ y ∈ ns, ∃ z ∈ ns, ∃ w ∈ ns,
      forward x y = true ∧ forward x z = true ∧ forward x w = true ∧
      forward y z = true ∧ forward y w = true ∧ forward z w = true ∧
      [x,y,z,w].Perm [a,b,c,d] := by
  let leN : Node → Node → Bool := fun x y => decide (x.1 ≤ y.1)
  have h := List.pairwise_mergeSort (le := leN)
    (by intro x y z; simp only [leN,decide_eq_true_eq]; exact le_trans)
    (by intro x y; simp only [leN,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _) [a,b,c,d]
  have e := List.mergeSort_perm [a,b,c,d] leN
  obtain ⟨x,y,z,w,he⟩ := List.length_eq_four.mp (show ([a,b,c,d].mergeSort leN).length = 4 from e.length_eq)
  rw [he] at e h
  have pw : [a,b,c,d].Pairwise (fun u v => step u v = true) := by
    simp [List.pairwise_cons,ab,ac,ad,bc,bd,cd]
  have ep := (e.pairwise_iff (R := fun u v => step u v = true) (fun t => flipStep t)).mpr pw
  have ok : [x,y,z,w].Pairwise (fun u v => forward u v = true) := by
    exact (h.and ep).imp (by intro u v p; exact Bool.and_eq_true_iff.mpr p)
  have ms : ∀ u ∈ [x,y,z,w], u ∈ ns := by
    intro u hu
    have hu' := e.mem_iff.mp hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu'
    rcases hu' with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨x,ms _ (by simp),y,ms _ (by simp),z,ms _ (by simp),w,ms _ (by simp),?_⟩
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at ok
  exact ⟨ok.1.1,ok.1.2.1,ok.1.2.2,ok.2.1.1,ok.2.1.2,ok.2.2.1,e⟩

private lemma orderedPresent {ns : List Node} {a b c d : Node} (ha : a ∈ ns) (hb : b ∈ ns)
    (hc : c ∈ ns) (hd : d ∈ ns)
    (ab : forward a b = true) (ac : forward a c = true) (ad : forward a d = true)
    (bc : forward b c = true) (bd : forward b d = true) (cd : forward c d = true) :
    ({a,b,c,d} : Finset Node) ∈ blocks ns := by
  unfold blocks
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,
    List.mem_filter.mpr ⟨hb,ab⟩,List.mem_flatMap.mpr ⟨c,
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hc,ac⟩,bc⟩,
    List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hd,ad⟩,bd⟩,cd⟩,rfl⟩⟩⟩⟩

private lemma present {ns : List Node} {a b c d : Node} (ha : a ∈ ns) (hb : b ∈ ns)
    (hc : c ∈ ns) (hd : d ∈ ns)
    (ab : step a b = true) (ac : step a c = true) (ad : step a d = true)
    (bc : step b c = true) (bd : step b d = true) (cd : step c d = true) :
    ({a,b,c,d} : Finset Node) ∈ blocks ns := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,xz,xw,yz,yw,zw,perm⟩ :=
    arrange ha hb hc hd ab ac ad bc bd cd
  have pres := orderedPresent hx hy hz hw xy xz xw yz yw zw
  have eq : [x,y,z,w].toFinset = [a,b,c,d].toFinset := by
    ext u
    exact List.mem_toFinset.trans (perm.mem_iff.trans List.mem_toFinset.symm)
  simp only [List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,insert_empty_eq] at eq
  rw [← eq]
  exact pres

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma inside {k : ℕ} {q : State} (hq : q ∈ stocks) {S : Cuts} (hS0 : S ∈ quads (board k q)) :
    ∃ Z ∈ blocks (nodes k), (∀ n ∈ Z, label q n) ∧ (codes Z).image paint = S := by

  obtain ⟨hS,m,pos,hz⟩ := mem_filter.mp hS0
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  obtain ⟨X,hX⟩ := card_pos.mp (show 0 < S.card by omega)
  have he : (S.erase X).card = 3 := by rw [card_erase_of_mem hX,hcard]
  obtain ⟨Y,Z,W,hyz,hyw,hzw,hrest⟩ := card_eq_three.mp he
  have hY : Y ∈ S.erase X := by rw [hrest]; simp
  have hZ : Z ∈ S.erase X := by rw [hrest]; simp
  have hW : W ∈ S.erase X := by rw [hrest]; simp
  obtain ⟨a,ha,la,rfl⟩ := rep (k := k) hq _ (hsub hX)
  obtain ⟨b,hb,lb,rfl⟩ := rep (k := k) hq _ (hsub (mem_erase.mp hY).2)
  obtain ⟨c,hc,lc,rfl⟩ := rep (k := k) hq _ (hsub (mem_erase.mp hZ).2)
  obtain ⟨d,hd,ld,rfl⟩ := rep (k := k) hq _ (hsub (mem_erase.mp hW).2)
  have za := hz _ hX
  have zb := hz _ (mem_erase.mp hY).2
  have zc := hz _ (mem_erase.mp hZ).2
  have zd := hz _ (mem_erase.mp hW).2

  have hd0 := present ha hb hc hd (nextStep pos la lb za zb (mem_erase.mp hY).1.symm)
    (nextStep pos la lc za zc (mem_erase.mp hZ).1.symm)
    (nextStep pos la ld za zd (mem_erase.mp hW).1.symm)
    (nextStep pos lb lc zb zc hyz) (nextStep pos lb ld zb zd hyw)
    (nextStep pos lc ld zc zd hzw)
  refine ⟨{a,b,c,d},hd0,?_,?_⟩
  · intro n hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · exact la
    · exact lb
    · exact lc
    · exact ld
  · simp only [codes,image_insert,image_singleton]
    rw [← hrest,insert_erase hX]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma blockEq (k u v : ℕ) : ({word k 0,word k 1,u,v} : Finset ℕ).image paint =
    couple k ∪ {paint u,paint v} := by
  have hc : couple k = {paint (word k 0),paint (word k 1)} := by
    unfold couple
    rw [show range 2 = ({0,1} : Finset ℕ) by decide,image_insert,image_singleton] <;> rfl
  rw [hc,image_insert,image_insert,image_insert,image_singleton]
  simp only [insert_union,singleton_union]

end SafeQuads
open SafeQuads
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma tiny {k q} (hk : k = 2 ∨ k = 5) (hq : q ∈ stocks) :
    ∀ T ∈ quads (board k q), ∃ U ∈ ({r 2,r 127,tile q.2.2} : Cuts),
    ∃ V ∈ ({r 11,r 146,tile q.2.1} : Cuts), T = couple k ∪ {U,V} := by
  intro T ht
  obtain ⟨S,hS,repS,rfl⟩ := inside (k := k) hq ht
  obtain ⟨u,hu,v,hv,au,av,e⟩ := SafeQuads.checked k (by simpa only [mem_insert,mem_singleton] using hk) S hS
  refine ⟨paint u.1,?_,paint v.1,?_,?_⟩
  · simp only [mem_insert,mem_singleton]
    rcases au with e|e|e
    · exact Or.inl (congrArg paint e)
    · exact Or.inr (Or.inl (congrArg paint e))
    · have h := Or.resolve_left (repS u hu) (show u.2 ≠ 42 by omega)
      rw [e] at h
      exact Or.inr (Or.inr (congrArg paint h))
  · simp only [mem_insert,mem_singleton]
    rcases av with e|e|e
    · exact Or.inl (congrArg paint e)
    · exact Or.inr (Or.inl (congrArg paint e))
    · have h := Or.resolve_left (repS v hv) (show v.2 ≠ 42 by omega)
      rw [e] at h
      exact Or.inr (Or.inr (congrArg paint h))
  · rw [e,blockEq]
end OY1
