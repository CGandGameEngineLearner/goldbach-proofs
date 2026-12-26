import Conjectures.TriangleLogSaving.Ol02.Strips

namespace Paired
open Finset Slice OE

open scoped symmDiff

variable {U : ℕ → ℕ} {i j u : ℕ}
noncomputable def yt (U : ℕ → ℕ) (i : ℕ) := edges (U i)
def ZeroAt (U : ℕ → ℕ) (i : ℕ) := i < 16 ∧ yt U i = ∅

lemma sym (h : Profile U) (hi : i < 16) (hj : j < 16) :
    yt U (i ^^^ j) = yt U i ∆ yt U j := by
  ext x
  simp only [yt,edges,h.xor _ hi _ hj,mem_symmDiff,mem_filter,rowMask_xor,Nat.testBit_xor]
  cases (rowMask (U i)).testBit (rid x) <;> cases (rowMask (U j)).testBit (rid x) <;>
    simp

lemma combine (h : Profile U) (a : ZeroAt U i) (b : ZeroAt U j) :
    ZeroAt U (i ^^^ j) := by
  exact ⟨Nat.xor_lt_two_pow (n:=4) a.1 b.1,by rw [sym h a.1 b.1,a.2,b.2,symmDiff_eq_empty]⟩

lemma origin (h : Profile U) : ZeroAt U 0 := by
  refine ⟨by decide,?_⟩
  have a := sym h (i:=0) (j:=0) (by decide) (by decide)
  rw [Nat.xor_self] at a
  exact a.trans (symmDiff_eq_empty.mpr rfl)

lemma slide (h : Profile U) (hi : i < 16) (a : ZeroAt U j) :
    yt U (i ^^^ j) = yt U i := by
  rw [sym h hi a.1,a.2]
  simp [Finset.symmDiff_def]

lemma single (h : Profile U) (a : ZeroAt U i) : ∃ b, Label U i b := by
  obtain ⟨b,hb,he⟩ := (decode h a.1 (s:=[]) (by simp) a.2.symm).2
  exact ⟨b,a.1,hb,by simpa only [OE.fold,List.foldr_nil,Nat.zero_xor] using he⟩

lemma total_three (h : Profile U) (hi : i < 16) (hj : j < 16)
    (he : yt U (i ^^^ j) = yt U u) (hlim : (trail U).card ≤ 5) :
    (yt U i).card + (yt U j).card + (yt U u).card ≤ 10 := by
  have hv : (yt U i ∪ yt U j).card ≤ 5 :=
    (card_le_card (union_subset (subset_trail hi) (subset_trail hj))).trans hlim
  have e := card_union_add_card_inter (yt U i) (yt U j)
  have r : (yt U i ∆ yt U j).card + (yt U i ∩ yt U j).card = (yt U i ∪ yt U j).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact card_sdiff_add_card_eq_card inf_le_sup
  rw [← he,sym h hi hj];omega

end Paired

namespace Paired
open Finset Slice OE

def members (i j : ℕ) := [0,i,j,i ^^^ j]
def goodSet (i j t u v : ℕ) :=
  let s := members i j
  decide (t < u) && decide (u < v) && decide (v < 16) &&
    s.contains (t ^^^ u ^^^ v) && (List.range 16).all fun k =>
    [0,t,u,v].any fun x => s.contains (k ^^^ x)
def shape (p : Plan) :=
  match p.2 with
  | [a,b,c] => goodSet p.1.1 p.1.2.1 a.1 b.1 c.1
  | _ => false

def partners (i : ℕ) := (List.range 16).filter (fun a => wgt a == wgt i)
def existsRoot (i j : ℕ) :=
  (partners i).all fun p => (partners j).all fun q =>
    wgt (p ^^^ q) != wgt (i ^^^ j) || (plans.map Prod.fst).contains (i,j,p,q)
def checks := (List.range 16).all fun i => (List.range 16).all fun j =>
  !(decide (0 < i) && decide (i < j) && decide (j < i ^^^ j)) || existsRoot i j
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma frames : checks = true ∧ plans.all shape = true := by decide +kernel

variable {i j t u v p q : ℕ}

lemma memRoot (hi : 0 < i) (hj : i < j) (hj' : j < 16) (hk : j < i ^^^ j)
    (hp : p < 16) (hq : q < 16) (h1 : wgt p = wgt i) (h2 : wgt q = wgt j)
    (h3 : wgt (p ^^^ q) = wgt (i ^^^ j)) :
    ∃ cs, ((i,j,p,q),cs) ∈ plans := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp frames.1 i
    (List.mem_range.mpr (hj.trans hj'))) j (List.mem_range.mpr hj')
  simp only [hi,hj,hk,decide_true,Bool.and_self,Bool.not_true,Bool.false_or] at h
  have m1 : p ∈ partners i := List.mem_filter.mpr ⟨List.mem_range.mpr hp,beq_iff_eq.mpr h1⟩
  have m2 : q ∈ partners j := List.mem_filter.mpr ⟨List.mem_range.mpr hq,beq_iff_eq.mpr h2⟩
  have v0 := List.all_eq_true.mp (List.all_eq_true.mp h _ m1) _ m2
  simp only [h3,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] at v0
  obtain ⟨⟨g,c⟩,he,hg⟩ := List.mem_map.mp v0
  change g = _ at hg
  subst g
  exact ⟨c,he⟩

lemma three_shape {g : Frame} {cs} (hp : (g,cs) ∈ plans) :
    ∃ t u v l m n, (t,l) ∈ cs ∧ (u,m) ∈ cs ∧ (v,n) ∈ cs ∧ goodSet g.1 g.2.1 t u v = true := by
  have h := List.all_eq_true.mp frames.2 _ hp
  unfold shape at h
  split at h
  next a b c e =>
    change cs = _ at e
    exact ⟨a.1,b.1,c.1,a.2,b.2,c.2,by simp [e],by simp [e],by simp [e],h⟩
  contradiction

end Paired

namespace Paired
open Finset Slice OE

open scoped symmDiff

variable {U : ℕ → ℕ} {i j x y t u v : ℕ}
lemma mem_zero (h : Profile U) (a : ZeroAt U i) (b : ZeroAt U j) {k}
    (hk : k ∈ members i j) : ZeroAt U k := by
  simp only [members,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact origin h
  · exact a
  · exact b
  exact combine h a b

lemma congruent (h : Profile U) (a : ZeroAt U i) (b : ZeroAt U j)
    (hx : x < 16) (e : x ^^^ y ∈ members i j) :
    yt U x = yt U y := by
  have h1 := slide h hx (mem_zero h a b e)
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h1
  exact h1.symm

lemma line_if {s : Finset ℕ} (a : ∀ i < 16, yt U i = ∅ ∨ yt U i = s) : oneDim U := by
  intro t ht
  rcases a _ ht with e|e
  · exact Or.inl e
  right
  apply Subset.antisymm (subset_trail ht)
  intro k hk
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp hk
  change k ∈ yt U u at he
  have b : yt U u ≠ ∅ := nonempty_iff_ne_empty.mp ⟨k,he⟩
  rw [(a _ (mem_range.mp hu)).resolve_left b,← e] at he
  exact he

lemma positive_three (h : Profile U) (a : ZeroAt U i) (b : ZeroAt U j)
    (hg : goodSet i j t u v = true) (hl : ¬oneDim U) (hlim : (trail U).card ≤ 5) :
    t < u ∧ u < v ∧ v < 16 ∧ 1 ≤ (yt U t).card ∧ 1 ≤ (yt U u).card ∧
    1 ≤ (yt U v).card ∧ (yt U t).card + (yt U u).card + (yt U v).card ≤ 10 := by
  simp only [goodSet,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hg
  obtain ⟨⟨⟨⟨htu,huv⟩,hv⟩,he⟩,ha⟩ := hg
  have ht := htu.trans (huv.trans hv)
  have hu := huv.trans hv
  have hm := congruent h a b (Nat.xor_lt_two_pow (n:=4) ht hu) he
  have d : yt U t ∆ yt U u = yt U v := (sym h ht hu).symm.trans hm
  have e : ∀ k < 16, yt U k = ∅ ∨ yt U k = yt U t ∨ yt U k = yt U u ∨ yt U k = yt U v := by
    intro k hk
    obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha _ (List.mem_range.mpr hk))
    have g := congruent h a b hk (List.contains_iff_mem.mp eq)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Or.inl (g.trans (origin h).2)
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inl g))
    exact Or.inr (Or.inr (Or.inr g))
  refine ⟨htu,huv,hv,?_,?_,?_,total_three h ht hu hm hlim⟩
  · apply card_pos.mpr;apply nonempty_iff_ne_empty.mpr
    intro y
    rw [y] at d
    simp only [Finset.symmDiff_def,empty_sdiff,sdiff_empty,empty_union] at d
    apply hl
    apply line_if (s:=yt U u)
    intro k hk
    have z := e k hk
    rw [y,← d] at z
    rcases z with z|z|z|z
    · exact Or.inl z
    · exact Or.inl z
    · exact Or.inr z
    exact Or.inr z
  · apply card_pos.mpr;apply nonempty_iff_ne_empty.mpr
    intro y
    rw [y] at d
    simp only [Finset.symmDiff_def,empty_sdiff,sdiff_empty,union_empty] at d
    apply hl
    apply line_if (s:=yt U t)
    intro k hk
    have z := e k hk
    rw [y,← d] at z
    rcases z with z|z|z|z
    · exact Or.inl z
    · exact Or.inr z
    · exact Or.inl z
    exact Or.inr z
  apply card_pos.mpr;apply nonempty_iff_ne_empty.mpr
  intro y
  rw [y,symmDiff_eq_empty] at d
  apply hl
  apply line_if (s:=yt U u)
  intro k hk
  have z := e k hk
  rw [y,d] at z
  rcases z with z|z|z|z
  · exact Or.inl z
  · exact Or.inr z
  · exact Or.inr z
  exact Or.inl z

end Paired

namespace Paired
open Finset Slice OE

variable {U : ℕ → ℕ} {i j p q : ℕ}

lemma weights (h : Profile U) (a : Label U i p) : wgt p = wgt i := by
  rw [← lwt a.2.1,← a.2.2,uwt h a.1]

lemma find_set (h : Profile U) (a : ZeroAt U i) (b : ZeroAt U j)
    (hi : 0 < i) (hj : i < j) (hk : j < i ^^^ j) :
    ∃ g cs, (g,cs) ∈ plans ∧ Along U g ∧ g.1 = i ∧ g.2.1 = j := by
  obtain ⟨p,x⟩ := single h a
  obtain ⟨q,y⟩ := single h b
  have xy : Label U (i ^^^ j) (p ^^^ q) :=
    ⟨Nat.xor_lt_two_pow (n:=4) a.1 b.1,Nat.xor_lt_two_pow (n:=4) x.2.1 y.2.1,
      by rw [h.xor i a.1 j b.1,lab_add x.2.1 y.2.1,x.2.2,y.2.2]⟩
  obtain ⟨cs,he⟩ := memRoot hi hj b.1 hk x.2.1 y.2.1 (weights h x) (weights h y) (weights h xy)
  exact ⟨_,cs,he,⟨x,y⟩,rfl,rfl⟩

lemma split_sizes {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a+b+c ≤ 10) :
    (a ≤ 3 ∧ b ≤ 3) ∨ (a ≤ 3 ∧ c ≤ 3) ∨ (b ≤ 3 ∧ c ≤ 3) ∨
    (a ≤ 2 ∧ b = 4) ∨ (a ≤ 2 ∧ c = 4) ∨ (b ≤ 2 ∧ c = 4) ∨
    (b ≤ 2 ∧ a = 4) ∨ (c ≤ 2 ∧ a = 4) ∨ (c ≤ 2 ∧ b = 4) := by omega

lemma solvePlane (s : scanned) (o : allSmall) (w : allLong)
    (h : Profile U) (a : ZeroAt U i) (b : ZeroAt U j)
    (hi : 0 < i) (hj : i < j) (hk : j < i ^^^ j)
    (hl : ¬oneDim U) (hlim : (trail U).card ≤ 5) : named U := by
  obtain ⟨g,cs,hp,he,rfl,rfl⟩ := find_set h a b hi hj hk
  obtain ⟨t,u,v,l,m,n,ht,hu,hv,hg⟩ := three_shape hp
  obtain ⟨tu,uv,hv',p1,p2,p3,hs⟩ := positive_three h a b hg hl hlim
  have tv := tu.trans uv
  have hu' := uv.trans hv'
  have ht' := tu.trans hu'
  rcases split_sizes p1 p2 p3 hs with d|d|d|d|d|d|d|d|d
  · exact joined s o h he hp ht hu ht' hu' hlim tu p1 d.1 p2 d.2
  · exact joined s o h he hp ht hv ht' hv' hlim tv p1 d.1 p3 d.2
  · exact joined s o h he hp hu hv hu' hv' hlim uv p2 d.1 p3 d.2
  · exact large s w h he hp ht hu ht' hu' tu.ne' hlim p1 d.1 d.2
  · exact large s w h he hp ht hv ht' hv' tv.ne' hlim p1 d.1 d.2
  · exact large s w h he hp hu hv hu' hv' uv.ne' hlim p2 d.1 d.2
  · exact large s w h he hp hu ht hu' ht' tu.ne hlim p2 d.1 d.2
  · exact large s w h he hp hv ht hv' ht' tv.ne hlim p3 d.1 d.2
  exact large s w h he hp hv hu hv' hu' uv.ne hlim p3 d.1 d.2

end Paired

namespace Paired
open Finset Slice OE

variable {U : ℕ → ℕ} {i j : ℕ}

lemma canonical (h : Profile U) (a : ZeroAt U i) (b : ZeroAt U j) (hi : 0 < i) (hj : i < j) :
    ∃ x y, ZeroAt U x ∧ ZeroAt U y ∧ 0 < x ∧ x < y ∧ y < x ^^^ y := by
  by_cases h1 : j < i ^^^ j
  · exact ⟨i,j,a,b,hi,hj,h1⟩
  have ng : i ^^^ j ≠ j := by
    intro e
    have k := congrArg (· ^^^ j) e
    simp [hi.ne'] at k
  have np : i ^^^ j ≠ i := by
    intro e
    have k := congrArg (i ^^^ ·) e
    simp [(hi.trans hj).ne'] at k
  have d : 0 < i ^^^ j := Nat.pos_of_ne_zero (by rw [Ne,Nat.xor_eq_zero_iff];exact hj.ne)
  have k := combine h a b
  by_cases f : i < i ^^^ j
  · exact ⟨i,i ^^^ j,a,k,hi,f,by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor];omega⟩
  exact ⟨i ^^^ j,i,k,a,d,by omega,by
    rw [Nat.xor_comm (i ^^^ j),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    exact hj⟩

def PairFree (U : ℕ → ℕ) := ∀ i j, ZeroAt U i → ZeroAt U j → 0 < i → 0 < j → i = j

lemma rank_two (s : scanned) (o : allSmall) (w : allLong) (h : Profile U)
    (hl : ¬oneDim U) (hlim : (trail U).card ≤ 5) (hn : ¬PairFree U) : named U := by
  have e (x y : ℕ) (a : ZeroAt U x) (b : ZeroAt U y) (hx : 0 < x) (hy : x < y) : named U := by
    obtain ⟨_,_,a',b',h1,h2,h3⟩ := canonical h a b hx hy
    exact solvePlane s o w h a' b' h1 h2 h3 hl hlim
  by_contra ht
  apply hn
  intro x y a b hx hy
  exact le_antisymm (le_of_not_gt fun f => ht (e _ _ b a hy f))
    (le_of_not_gt fun f => ht (e _ _ a b hx f))

end Paired

namespace Paired
open OE Slice

def nextCases := ∀ U, Profile U → 3 ≤ (trail U).card →
  (trail U).card ≤ 5 → PairFree U → named U

end Paired
