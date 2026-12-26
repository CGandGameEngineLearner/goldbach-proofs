import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Incidence

/-!
For odd regular cores of degree at least five we can concatenate the
label sequences of arbitrary trails. In particular no parity restriction
on the length of a component or of a trail is needed.
-/

namespace BAM.Board
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t)

inductive Track : Finset E → E → E → Prop
| unit (a b : E) (ne : a ≠ b) (eq : B.L a = B.L b) : Track {a,b} a b
| join {S P : Finset E} {a b c d : E} (s : Track S a b) (p : Track P c d)
    (dis : Disjoint S P) (mid : B.R b = B.R c) : Track (S ∪ P) a d

inductive Plan : Finset E → Finset E → Prop
| empty : Plan ∅ ∅
| cons {S P T : Finset E} {a b : E} (s : B.Track S a b) (p : Plan P T)
    (dis : Disjoint S P) : Plan (S ∪ P) (insert a (insert b T))

variable {B} {a b : E} {S P T : Finset E}

theorem Track.flip (h : B.Track S a b) : B.Track S b a := by
  induction h with
  | unit a b ne eq => rw [pair_comm]; exact .unit _ _ ne.symm eq.symm
  | join s p dis mid ih jh =>
    rw [union_comm]
    exact .join jh ih dis.symm mid.symm

theorem Track.ends (h : B.Track S a b) : a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ Even S.card := by
  induction h with
  | unit a b ne eq => simp [ne]
  | join s p dis mid ih jh =>
    obtain ⟨ha,_,_,hs⟩ := ih
    obtain ⟨_,hb,_,hp⟩ := jh
    refine ⟨mem_union_left _ ha,mem_union_right _ hb,?_,?_⟩
    · exact fun e => disjoint_left.mp dis (e ▸ ha) hb
    · rw [card_union_of_disjoint dis]
      exact hs.add hp

theorem Plan.sub (h : B.Plan S T) : T ⊆ S := by
  induction h with
  | empty => exact Subset.rfl
  | cons s p dis ih =>
    exact insert_subset (mem_union_left _ s.ends.1)
      (insert_subset (mem_union_left _ s.ends.2.1) (ih.trans subset_union_right))

theorem Plan.split (h : B.Plan S T) (ha : a ∈ T) :
    ∃ (b : E) (U V W : Finset E), B.Track U a b ∧ B.Plan V W ∧
      Disjoint U V ∧ S = U ∪ V ∧ T = insert a (insert b W) := by
  induction h with
  | empty => simp at ha
  | @cons U V W c d s p dis ih =>
    rcases mem_insert.mp ha with rfl|ht
    · exact ⟨_,_,_,_,s,p,dis,rfl,rfl⟩
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨_,_,_,_,s.flip,p,dis,rfl,insert_comm ..⟩
    obtain ⟨b,J,K,L,u,v,djk,rfl,rfl⟩ := ih ht
    obtain ⟨duj,duk⟩ := disjoint_union_right.mp dis
    refine ⟨b,J,U ∪ K,_,u,.cons s v duk,disjoint_union_right.mpr ⟨duj.symm,djk⟩,?_,?_⟩
    · ac_rfl
    · ext x
      simp only [mem_insert]
      tauto

theorem Plan.parity (h : B.Plan S T) (y : Y) :
    (S.filter (fun e => B.R e = y)).card % 2 =
    (T.filter (fun e => B.R e = y)).card % 2 := by
  have aux : ∀ {U : Finset E} {u v : E}, B.Track U u v →
      (U.filter (fun e => B.R e = y)).card % 2 =
        ((if B.R u = y then 1 else 0) + (if B.R v = y then 1 else 0)) % 2 := by
    intro U u v h
    induction h with
    | unit u v ne eq =>
      by_cases hu : B.R u = y <;> by_cases hv : B.R v = y <;> simp [filter_insert,filter_singleton,hu,hv,ne]
    | join s p dis mid ih jh =>
      rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
      rw [mid] at ih
      split_ifs at * <;> omega
  induction h with
  | empty => rfl
  | @cons U V W c d s p dis ih =>
    have hc := disjoint_left.mp dis s.ends.1
    have hd := disjoint_left.mp dis s.ends.2.1
    have hcw : c ∉ W := fun h => hc (p.sub h)
    have hdw : d ∉ W := fun h => hd (p.sub h)
    have hsf := aux s
    rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
    have hcc : c ∉ W.filter (fun e => B.R e = y) := fun h => hcw (mem_filter.mp h).1
    have hdd : d ∉ W.filter (fun e => B.R e = y) := fun h => hdw (mem_filter.mp h).1
    have hcd := s.ends.2.2.1
    by_cases hcy : B.R c = y <;> by_cases hdy : B.R d = y <;>
      simp [filter_insert,hcy,hdy,hcc,hdd,hcd] at hsf ⊢ <;> omega

theorem Plan.reduce (h : B.Plan S T) (y : Y) (hm : 2 < (T.filter (fun e => B.R e = y)).card) :
    ∃ W, B.Plan S W ∧ W.card < T.card := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (T.filter (fun e => B.R e = y)).card)
  obtain ⟨b,U,V,W,s,p,dis,rfl,rfl⟩ := h.split (mem_filter.mp ha).1
  have hW : (W.filter (fun e => B.R e = y)).Nonempty := by
    by_contra hn
    have hle : ((insert a (insert b W)).filter (fun e => B.R e = y)) ⊆ ({a,b} : Finset E) := by
      intro e he
      obtain ⟨he,hy⟩ := mem_filter.mp he
      rcases mem_insert.mp he with rfl|he
      · simp
      rcases mem_insert.mp he with rfl|he
      · simp
      exact (hn ⟨e,mem_filter.mpr ⟨he,hy⟩⟩).elim
    have := card_le_card hle
    rw [card_pair s.ends.2.2.1] at this
    omega
  obtain ⟨c,hc⟩ := hW
  obtain ⟨d,J,K,L,u,v,djk,rfl,rfl⟩ := p.split (mem_filter.mp hc).1
  obtain ⟨duj,duk⟩ := disjoint_union_right.mp dis
  have hs := s.flip.join u duj ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)
  refine ⟨insert b (insert d L),?_,card_lt_card ?_⟩
  · rw [← union_assoc]
    exact .cons hs v (disjoint_union_left.mpr ⟨duk,djk⟩)
  · refine ⟨?_,?_⟩
    · intro x hx
      simp only [mem_insert] at hx ⊢
      tauto
    · intro hl
      have h := hl (mem_insert_self a _)
      rcases mem_insert.mp h with h|h
      · exact s.ends.2.2.1 h
      exact disjoint_left.mp dis s.ends.1 (p.sub (mem_insert_of_mem h))

theorem existence_plan (B : Board X Y E 2 t) :
    ∃ T, B.Plan univ T := by
  suffices ∀ A : Finset X, ∃ T, B.Plan (univ.filter (fun e => B.L e ∈ A)) T by
    simpa using this univ
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,by simpa using (Plan.empty (B := B))⟩
  | @insert x A hx ih =>
    obtain ⟨T,p⟩ := ih
    obtain ⟨a,b,ne,he⟩ := card_eq_two.mp (B.left_deg x)
    have hd : Disjoint {a,b} (univ.filter (fun e => B.L e ∈ A)) := by
      rw [← he]
      apply disjoint_left.mpr
      intro i hi hj
      exact hx ((mem_filter.mp hi).2 ▸ (mem_filter.mp hj).2)
    have hr : univ.filter (fun e => B.L e ∈ insert x A) =
        {a,b} ∪ univ.filter (fun e => B.L e ∈ A) := by
      rw [← he]
      ext
      simp
    have hbl : B.L a = B.L b := by
      have h (i : E) (hi : i ∈ ({a,b} : Finset E)) : B.L i = x :=
        (mem_filter.mp (show i ∈ univ.filter (fun e => B.L e = x) by rw [he]; exact hi)).2
      exact (h a (by simp)).trans (h b (by simp)).symm
    rw [hr]
    exact ⟨_,.cons (.unit a b ne hbl) p hd⟩

theorem odd_plan (B : Board X Y E 2 t) (ho : Odd t) :
    ∃ T, B.Plan univ T ∧ ∀ y, (T.filter (fun e => B.R e = y)).card = 1 := by
  classical
  obtain ⟨T,p⟩ := B.existence_plan
  obtain ⟨W,hW,hm⟩ := Finset.exists_min_image (univ.filter (B.Plan univ)) Finset.card
    ⟨T,by simp [p]⟩
  have hp := (mem_filter.mp hW).2
  refine ⟨W,hp,fun y => ?_⟩
  have hy := hp.parity y
  rw [B.right_deg] at hy
  have hle : ¬ 2 < (W.filter (fun e => B.R e = y)).card := by
    intro hh
    obtain ⟨Z,hZ,hz⟩ := hp.reduce y hh
    exact (hm Z (by simp [hZ])).not_gt hz
  obtain ⟨u,hu⟩ := ho
  omega

end BAM.Board

namespace BAM.Board
open Finset

def up (m i : ℕ) := if i % 2 = 0 then 2*m - i else i
def dn (m i : ℕ) := if i % 2 = 0 then 2*m - i - 1 else i + 1

theorem slot_bounds {m i : ℕ} (h : i < m) :
    1 ≤ up m i ∧ up m i ≤ 2*m ∧ 1 ≤ dn m i ∧ dn m i ≤ 2*m ∧ up m i ≠ dn m i := by
  unfold up dn
  split <;> omega

theorem slot_adj {m i : ℕ} (h : i + 1 < m) : dn m i + up m (i+1) = 2*m := by
  unfold dn up
  split_ifs <;> omega

theorem slot_disj {m i j z : ℕ} (hi : i < m) (hj : j < m)
    (hzi : z = up m i ∨ z = dn m i) (hzj : z = up m j ∨ z = dn m j) : i = j := by
  unfold up dn at *
  split_ifs at * <;> omega

theorem slot_inj {m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : up m i + dn m i = up m j + dn m j) : i = j := by
  unfold up dn at h
  split_ifs at h <;> omega

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t)

structure Slots (m l : ℕ) (S : Finset E) (f : E → ℕ) : Prop where
  even : Even S.card
  size : l + S.card / 2 ≤ m
  inj : Set.InjOn f S
  pair : ∀ e ∈ S, ∃ i, l ≤ i ∧ i < l + S.card / 2 ∧ ∃ a ∈ S, ∃ b ∈ S,
    (e = a ∨ e = b) ∧ B.L a = B.L b ∧ f a = up m i ∧ f b = dn m i

variable {B} {a b : E} {S P T : Finset E} {m l : ℕ} {f g : E → ℕ}

theorem Slots.loc (h : B.Slots m l S f) (a : E) (ha : a ∈ S) :
    ∃ i, l ≤ i ∧ i < l + S.card / 2 ∧ (f a = up m i ∨ f a = dn m i) := by
  obtain ⟨i,u,v,b,_,c,_,e,_,hb,hc⟩ := h.pair a ha
  refine ⟨i,u,v,?_⟩
  rcases e with rfl|rfl <;> simp_all only [true_or,or_true]

theorem Slots.append (h : B.Slots m l S f) (k : B.Slots m (l + S.card / 2) P g)
    (hd : Disjoint S P) :
    ∃ w, B.Slots m l (S ∪ P) w ∧ (∀ a ∈ S, w a = f a) ∧ (∀ a ∈ P, w a = g a) := by
  let w (a : E) := if a ∈ S then f a else g a
  have ws : ∀ a ∈ S, w a = f a := fun a ha => if_pos ha
  have wp : ∀ a ∈ P, w a = g a := fun a ha => if_neg (disjoint_right.mp hd ha)
  have ht (a b : E) (ha : a ∈ S) (hb : b ∈ P) (he : w a = w b) : False := by
    rw [ws a ha,wp b hb] at he
    obtain ⟨i,il,ir,hi⟩ := h.loc a ha
    obtain ⟨j,jl,jr,hj⟩ := k.loc b hb
    rw [← he] at hj
    have := slot_disj (ir.trans_le h.size) (jr.trans_le k.size) hi hj
    omega
  have hc : (S ∪ P).card / 2 = S.card / 2 + P.card / 2 := by
    rw [card_union_of_disjoint hd]
    obtain ⟨a,ha⟩ := h.even
    omega
  refine ⟨w,⟨?_,?_,?_,?_⟩,ws,wp⟩
  · rw [card_union_of_disjoint hd]
    exact h.even.add k.even
  · rw [hc,← Nat.add_assoc]
    exact k.size
  · intro a ha b hb he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact h.inj ha hb ((ws a ha).symm.trans (he.trans (ws b hb)))
    · exact (ht a b ha hb he).elim
    · exact (ht b a hb ha he.symm).elim
    · exact k.inj ha hb ((wp a ha).symm.trans (he.trans (wp b hb)))
  · intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨i,u,v,a,ha,b,hb,hx,hy,hz,ht⟩ := h.pair e he
      exact ⟨i,u,by omega,a,mem_union_left _ ha,b,mem_union_left _ hb,hx,hy,
        (ws a ha).trans hz,(ws b hb).trans ht⟩
    · obtain ⟨i,u,v,a,ha,b,hb,hx,hy,hz,ht⟩ := k.pair e he
      exact ⟨i,by omega,by omega,a,mem_union_right _ ha,b,mem_union_right _ hb,hx,hy,
        (wp a ha).trans hz,(wp b hb).trans ht⟩

theorem Slots.single (B : Board X Y E 2 t) (h : l < m)
    (ne : a ≠ b) (he : B.L a = B.L b) :
    ∃ f, B.Slots m l {a,b} f ∧ f a = up m l ∧ f b = dn m l := by
  let f (e : E) := if e = a then up m l else dn m l
  have ha : f a = up m l := if_pos rfl
  have hb : f b = dn m l := if_neg ne.symm
  have hu := (slot_bounds h).2.2.2.2
  refine ⟨f,⟨by simp [ne], by simpa [ne] using h, ?_,?_⟩,ha,hb⟩
  · intro x hx y hy e
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact (hu (ha.symm.trans (e.trans hb))).elim | exact (hu (ha.symm.trans (e.symm.trans hb))).elim
  · intro e hmem
    exact ⟨l,le_rfl,by simp [ne],a,by simp,b,by simp,by simpa using hmem,he,ha,hb⟩

end BAM.Board

namespace BAM.Board
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t)

def dev (m : ℕ) (f : E → ℕ) (y : Y) (e : E) : ℤ :=
  if B.R e = y then (f e : ℤ) - m else 0

variable {B} {a b : E} {S P T : Finset E} {m l : ℕ} {f g : E → ℕ}

theorem dev_eq (B : Board X Y E 2 t) (he : ∀ e ∈ S, f e = g e) (m : ℕ) (y : Y) :
    ∑ e ∈ S, B.dev m f y e = ∑ e ∈ S, B.dev m g y e := by
  exact sum_congr rfl fun e h => by unfold dev; rw [he e h]

theorem Track.label (h : B.Track S a b) (hl : l + S.card / 2 ≤ m) :
    ∃ f, B.Slots m l S f ∧ f a = up m l ∧ f b = dn m (l + S.card / 2 - 1) ∧
      ∀ y, ∑ e ∈ S, B.dev m f y e = B.dev m f y a + B.dev m f y b := by
  induction h generalizing l with
  | unit a b ne he =>
    have hh : l < m := by rw [card_pair ne] at hl; omega
    obtain ⟨f,s,u,v⟩ := Slots.single B hh ne he
    refine ⟨f,s,u,by simpa [ne] using v,fun y => ?_⟩
    rw [sum_pair ne]
  | @join S P a b c d s p dis mid ih jh =>
    rw [card_union_of_disjoint dis] at hl
    obtain ⟨r,hr⟩ := s.ends.2.2.2
    have hS : 0 < S.card := card_pos.mpr ⟨a,s.ends.1⟩
    have hP : 0 < P.card := card_pos.mpr ⟨c,p.ends.1⟩
    obtain ⟨q,hq⟩ := p.ends.2.2.2
    obtain ⟨f,hf,fa,fb,fy⟩ := ih (l:=l) (by omega)
    obtain ⟨g,hg,gc,gd,gy⟩ := jh (l:=l+S.card/2) (by omega)
    obtain ⟨w,hw,ws,wp⟩ := hf.append hg dis
    refine ⟨w,hw,(ws a s.ends.1).trans fa,?_,fun y => ?_⟩
    · rw [wp d p.ends.2.1,gd,card_union_of_disjoint dis]
      congr 1
      omega
    · rw [sum_union dis,B.dev_eq ws,B.dev_eq wp,fy,gy]
      have had := slot_adj (m:=m) (i:=l+S.card/2-1) (by omega)
      rw [show l + S.card / 2 - 1 + 1 = l + S.card / 2 by omega] at had
      have hz : B.dev m f y b + B.dev m g y c = 0 := by
        unfold dev
        rw [mid,fb,gc]
        split <;> omega
      have ha : B.dev m w y a = B.dev m f y a := by unfold dev; rw [ws a s.ends.1]
      have hd : B.dev m w y d = B.dev m g y d := by unfold dev; rw [wp d p.ends.2.1]
      omega

theorem Plan.label (h : B.Plan S T) (hl : l + S.card / 2 ≤ m) :
    ∃ f, B.Slots m l S f ∧ ∀ y, ∑ e ∈ S, B.dev m f y e = ∑ e ∈ T, B.dev m f y e := by
  induction h generalizing l with
  | empty =>
    refine ⟨fun _ => 0,⟨by simp,hl,?_,?_⟩,fun _ => rfl⟩ <;> simp
  | @cons U V W a b s p dis ih =>
    rw [card_union_of_disjoint dis] at hl
    obtain ⟨f,hf,fa,fb,fy⟩ := s.label (m:=m) (l:=l) (by omega)
    obtain ⟨g,hg,gy⟩ := ih (l:=l+U.card/2) (by omega)
    obtain ⟨w,hw,ws,wp⟩ := hf.append hg dis
    have ha : a ∉ W := fun h => disjoint_left.mp dis s.ends.1 (p.sub h)
    have hb : b ∉ W := fun h => disjoint_left.mp dis s.ends.2.1 (p.sub h)
    have wp' : ∀ e ∈ W, w e = g e := fun e h => wp e (p.sub h)
    refine ⟨w,hw,fun y => ?_⟩
    rw [sum_union dis,B.dev_eq ws,B.dev_eq wp,fy,gy,
      sum_insert (by simp [ha,s.ends.2.2.1]),sum_insert hb,B.dev_eq wp']
    rw [← Int.add_assoc]
    unfold dev
    rw [ws a s.ends.1,ws b s.ends.2.1]

end BAM.Board

namespace BAM.Board
open Finset
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] {t : ℕ}
    (B : Board X Y E 2 t)

variable {B} {f : E → ℕ} {m : ℕ}

theorem Slots.row (h : B.Slots m 0 univ f) (x : X) :
    ∃ i, i < m ∧ (∑ e with B.L e = x, f e) = up m i + dn m i ∧
      ∃ a, B.L a = x ∧ f a = up m i := by
  obtain ⟨e,_,_,he,_⟩ := B.exists_two x
  obtain ⟨i,_,hi,a,_,b,_,eq,heq,fa,fb⟩ := h.pair e (mem_univ _)
  have hax : B.L a = x := by rcases eq with rfl|rfl <;> simp_all only [he,heq]
  have him := hi.trans_le h.size
  have hne : a ≠ b := fun e => (slot_bounds him).2.2.2.2
    (fa.symm.trans ((congrArg f e).trans fb))
  refine ⟨i,him,?_,a,hax,fa⟩
  rw [B.two_row hne hax (heq.symm.trans hax),sum_pair hne,fa,fb]

theorem dev_eval (B : Board X Y E 2 t) (S : Finset E) (m : ℕ) (f : E → ℕ) (y : Y) :
    ∑ e ∈ S, B.dev m f y e =
    (↑(∑ e ∈ S with B.R e = y, f e) : ℤ) - ((S.filter (fun e => B.R e = y)).card : ℤ) * m := by
  unfold dev
  rw [← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_sum]

theorem odd_high (B : Board X Y E 2 t) (h5 : 5 ≤ t) (ho : Odd t) : B.Solved := by
  let m := Fintype.card X
  have hm : Fintype.card E = 2*m := (B.card_left).trans (Nat.mul_comm _ _)
  obtain ⟨T,p,hT⟩ := B.odd_plan ho
  obtain ⟨f,hf,hdev⟩ := p.label (l:=0) (m:=m) (by rw [card_univ,hm]; omega)
  have hi : Function.Injective f := fun a b he => hf.inj (mem_univ _) (mem_univ _) he
  have hr (e : E) : 1 ≤ f e ∧ f e ≤ Fintype.card E := by
    obtain ⟨i,_,h,he⟩ := hf.loc e (mem_univ _)
    have := slot_bounds (h.trans_le hf.size)
    omega
  have hc (y : Y) : ∃ a, B.R a = y ∧
      (∑ e with B.R e = y, f e) + m = t * m + f a := by
    obtain ⟨a,ha⟩ := card_eq_one.mp (hT y)
    have hy : B.R a = y := (mem_filter.mp (show a ∈ T.filter (fun e => B.R e = y) by
      rw [ha]; simp)).2
    have ht := hdev y
    rw [B.dev_eval,B.dev_eval,B.right_deg,hT,ha,sum_singleton] at ht
    push_cast at ht
    refine ⟨a,hy,?_⟩
    exact_mod_cast (show ((∑ e with B.R e = y, f e) : ℤ) + m = (t : ℤ)*m + f a by
      omega)
  refine ⟨f,bij_labels hi hr,?_,?_,?_⟩
  · intro x z he
    obtain ⟨i,hi',hx,a,ha,hfa⟩ := hf.row x
    obtain ⟨j,hj,hz,b,hb,hfb⟩ := hf.row z
    have heq := slot_inj hi' hj (hx.symm.trans (he.trans hz))
    subst j
    exact ha.symm.trans ((congrArg B.L (hi (hfa.trans hfb.symm))).trans hb)
  · intro y z he
    obtain ⟨a,ha,hfa⟩ := hc y
    obtain ⟨b,hb,hfb⟩ := hc z
    dsimp only at he
    exact ha.symm.trans ((congrArg B.R (hi (show f a = f b by omega))).trans hb)
  · intro x y
    obtain ⟨i,him,hx,_⟩ := hf.row x
    obtain ⟨a,_,ha⟩ := hc y
    have hma := Nat.mul_le_mul_right m h5
    have := slot_bounds him
    have := (hr a).1
    omega

end BAM.Board
