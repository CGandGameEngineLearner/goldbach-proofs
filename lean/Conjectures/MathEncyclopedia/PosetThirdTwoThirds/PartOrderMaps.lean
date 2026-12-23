import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartDoorTotals
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartRecipeDiff

/- OrderMaps -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical

noncomputable section
namespace Balance

variable {P : Type} [PartialOrder P] [DecidableEq P] [Fintype P]
  {u v w : List P} {f : P →o ℕ}

def orderMap (w : List P) : P →o ℕ :=
  if h : Ext univ w then
    ⟨fun x => w.idxOf x + 1, by
      intro x y hxy
      rcases hxy.eq_or_lt with rfl|h'
      · exact le_rfl
      · exact Nat.add_le_add_right
          (h.respects (mem_univ x) (mem_univ y) h').le 1⟩
  else ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

theorem val_orderMap (hw : Ext univ w) (x : P) :
    orderMap w x = w.idxOf x + 1 := by simp only [orderMap,dite_eq_left hw];rfl

theorem range_orderMap (hw : Ext univ w) :
    Set.range (orderMap w) = Set.Icc 1 (Nat.card P) := by
  rw [Nat.card_eq_fintype_card,← card_univ,← hw.len]
  ext i
  constructor
  · rintro ⟨x,rfl⟩
    rw [val_orderMap hw]
    exact ⟨Nat.le_add_left 1 _, Nat.succ_le_of_lt (hw.pos (mem_univ x))⟩
  · rintro ⟨hl,hu⟩
    have hi : i-1 < w.length := by omega
    exact ⟨w[i-1],by rw [val_orderMap hw,hw.at_index hi]; omega⟩

theorem orderMap_inj (hu : Ext univ u) (hv : Ext univ v)
    (h : orderMap u = orderMap v) : u = v := by
  have eq (x : P) : u.idxOf x = v.idxOf x := by
    have e := congrArg (fun j : P →o ℕ => j x) h
    change orderMap u x = orderMap v x at e
    rwa [val_orderMap hu,val_orderMap hv,Nat.add_right_cancel_iff] at e
  exact hu.eq hv fun _ _ _ _ hij => by rwa [← eq, ← eq]

omit [PartialOrder P] [DecidableEq P] [Fintype P] in
theorem aligned_le {f g : P → ℕ} (hr : Set.range g ⊆ Set.range f)
    (hc : ∀ x y, f x < f y → g x < g y) (x : P) :
    f x ≤ g x := by
  by_contra! h
  obtain ⟨y,hy⟩ := hr (Set.mem_range_self (f := g) x)
  have hl : f y < f x := hy.trans_lt h
  exact (hc y x hl).not_ge (hy ▸ aligned_le hr hc y : g x ≤ g y)
termination_by f x

theorem has_word (hr : Set.range f = Set.Icc 1 (Nat.card P)) :
    ∃ w, Ext univ w ∧ orderMap w = f := by
  have him : univ.image f = Icc 1 (Nat.card P) := by
    apply Finset.coe_injective
    rw [coe_image,coe_univ,Set.image_univ,hr,coe_Icc]
  have hi : Injective f := by
    have h : Set.InjOn f ↑(univ : Finset P) := card_image_iff.mp (by
      rw [him,Nat.card_Icc,Nat.card_eq_fintype_card,card_univ];omega)
    exact fun a b => h (mem_univ a) (mem_univ b)
  obtain ⟨w,hw,hc⟩ := sorted_word univ (r := fun a => f a)
    (fun _ _ h => Subtype.ext (hi h))
    (fun _ _ h => lt_of_le_of_ne (f.monotone h.le) fun he => h.ne (Subtype.ext (hi he)))
  refine ⟨w, hw, OrderHom.ext _ _ (funext fun x => ?_)⟩
  have ra : Set.range (orderMap w) = Set.range f := (range_orderMap hw).trans hr.symm
  have h₁ (a b : P) (h : orderMap w a < orderMap w b) : f a < f b := by
    rw [val_orderMap hw,val_orderMap hw] at h
    exact hc ⟨a,mem_univ a⟩ ⟨b,mem_univ b⟩ (by dsimp;omega)
  have h₂ (a b : P) (h : f a < f b) : orderMap w a < orderMap w b := by
    rcases lt_trichotomy (orderMap w a) (orderMap w b) with h'|h'|h'
    · exact h'
    · rw [val_orderMap hw,val_orderMap hw,Nat.add_right_cancel_iff,hw.inj (mem_univ a)] at h'
      exact (h.ne (congrArg f h')).elim
    · exact (h.not_gt (h₁ _ _ h')).elim
  exact le_antisymm (aligned_le ra.ge h₁ x) (aligned_le ra.le h₂ x)

theorem count_map (I : Finset (List P)) (h : I ⊆ orders univ) :
    (↑(I.image orderMap) : Set (P →o ℕ)).ncard = I.card := by
  rw [Set.ncard_coe_finset]
  exact card_image_iff.mpr fun _ hw _ hv =>
    orderMap_inj (mem_orders.mp (h hw)) (mem_orders.mp (h hv))

theorem balance_maps (h : ¬separated (univ : Finset P))
    (E : Set (P →o ℕ)) (he : ∀ f : P →o ℕ, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, (({f ∈ E | f x < f y}.ncard : ℚ) / E.ncard) ∈ Set.Icc (1/3) (2/3) := by
  unfold separated at h
  push Not at h
  obtain ⟨x,hx,y,hy,hne,h₁,h₂⟩ := h
  have hu : prob univ x y ≤ 2/3 := by linarith [prob_add hx hne]
  have hcard : E.ncard = (orders (univ : Finset P)).card := by
    rw [← count_map _ (Subset.refl (orders univ))]
    congr 1
    ext f
    rw [he,mem_coe,mem_image]
    exact ⟨fun hf => by
      obtain ⟨w,hw,rfl⟩ := has_word hf
      exact ⟨w,mem_orders.mpr hw,rfl⟩,by
      rintro ⟨w,hw,rfl⟩
      exact range_orderMap (mem_orders.mp hw)⟩
  have hpair : {f ∈ E | f x < f y}.ncard =
      ((orders univ).filter (fun w => w.idxOf x < w.idxOf y)).card := by
    rw [← count_map _ (filter_subset _ _)]
    congr 1
    ext f
    rw [Set.mem_ofPred_eq,he,mem_coe,mem_image]
    constructor
    · rintro ⟨hf,hlt⟩
      obtain ⟨w,hw,rfl⟩ := has_word hf
      rw [val_orderMap hw,val_orderMap hw] at hlt
      exact ⟨w,mem_filter.mpr ⟨mem_orders.mpr hw,by omega⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hw,hxy⟩ := mem_filter.mp hw
      have hf := mem_orders.mp hw
      exact ⟨range_orderMap hf,by rw [val_orderMap hf,val_orderMap hf];omega⟩
  refine ⟨x,y,?_⟩
  rw [Set.mem_Icc,hpair,hcard]
  rw [prob,av_hit] at h₁ hu
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact h₁
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact hu

end Balance
end
end

/- OrderStart -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y z : P} {u v w : List P} {i j k m n : ℕ}

omit [DecidableEq P] in
theorem available_below (hy : y ∈ S) : ∃ x, available S x ∧ x ≤ y := by
  obtain ⟨x,hx,hm⟩ := exists_minimal
    (show (S.filter (· ≤ y)).Nonempty from ⟨y,mem_filter.mpr ⟨hy,le_rfl⟩⟩)
  obtain ⟨hx,hxy⟩ := mem_filter.mp hx
  exact ⟨x,⟨hx,fun a ha h => le_antisymm h (hm (mem_filter.mpr ⟨ha,h.trans hxy⟩) h)⟩,hxy⟩

theorem first_av (hx : x ∈ S) (hl : ∀ y ∈ S, x ≤ y) (f : List P → ℝ) :
    av (orders S) f = av (orders (S.erase x)) (fun w => f (x::w)) := by
  have hs : S.Nonempty := ⟨x,hx⟩
  have hz (y : P) (hy : y ∈ S) (hn : y ≠ x) : startP S y = 0 :=
    startP_zero fun ha => hn (ha.2 x hx (hl y hy)).symm
  have hh := startP_sum hs
  rw [sum_eq_single_of_mem x hx hz] at hh
  rw [av_head hs,sum_eq_single_of_mem x hx
    (fun y hy hn => by rw [hz y hy hn,zero_mul]),hh,one_mul]

theorem first_prob (hx : x ∈ S) (hl : ∀ y ∈ S, x ≤ y)
    (hy : y ≠ x) (hz : z ≠ x) : prob S y z = prob (S.erase x) y z := by
  rw [prob,first_av hx hl,prob]
  refine av_congr fun w _ => ?_
  rw [List.idxOf_cons_ne w hy.symm,List.idxOf_cons_ne w hz.symm,Nat.succ_lt_succ_iff]

theorem separated.erase_first (h : separated S) (hx : x ∈ S) (hl : ∀ y ∈ S, x ≤ y) :
    separated (S.erase x) := by
  intro y hy z hz hn
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  obtain ⟨hz',hz⟩ := mem_erase.mp hz
  rw [← first_prob hx hl hy' hz',← first_prob hx hl hz' hy']
  exact h _ hy _ hz hn

theorem separated.new_first (h : separated S) (hx : x ∉ S) (hl : ∀ y ∈ S, x ≤ y) :
    separated (insert x S) := by
  have ha := mem_insert_self x S
  have ht (a : P) (hh : a ∈ insert x S) : x ≤ a :=
    (mem_insert.mp hh).elim (fun e => e.ge) (hl a)
  intro y hy z hz hn
  rcases eq_or_ne y x with rfl|e
  · have hh := prob_certain ha hz (lt_of_le_of_ne (ht z hz) hn)
    right
    linarith only [hh,prob_add ha hn]
  rcases eq_or_ne z x with rfl|e'
  · have hh := prob_certain ha hy (lt_of_le_of_ne (ht y hy) hn.symm)
    left
    linarith only [hh,prob_add ha hn.symm]
  rw [first_prob ha ht e e',first_prob ha ht e' e,erase_insert hx]
  exact h _ ((mem_insert.mp hy).resolve_left e) _ ((mem_insert.mp hz).resolve_left e') hn

theorem separated.new_last (h : separated S) (hx : x ∉ S) (hl : ∀ y ∈ S, y ≤ x) :
    separated (insert x S) := by
  have he := separated.new_first (P := Pᵒᵈ) h.dual hx hl
  exact he.dual

def Many (S : Finset P) := ∃ x y, available S x ∧ available S y ∧ x ≠ y

theorem comparison_of_no_many
    (no : ∀ (T : Finset P), separated T → Many T → False)
    (h : separated S) : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a ha b hb
    obtain ⟨x,hx,_⟩ := available_below ha
    have hl (y : P) (hy : y ∈ S) : x ≤ y := by
      obtain ⟨z,hz,he⟩ := available_below hy
      have ht : x = z := by_contra (fun hn => no S h ⟨x,z,hx,hz,hn⟩)
      exact ht ▸ he
    rcases eq_or_ne a x with rfl|e
    · exact Or.inl (hl b hb)
    rcases eq_or_ne b x with rfl|e'
    · exact Or.inr (hl a ha)
    exact ih _ (erase_ssubset hx.1) (h.erase_first hx.1 hl) a (mem_erase.mpr ⟨e,ha⟩)
      b (mem_erase.mpr ⟨e',hb⟩)

end Balance
end
end

/- AddPoint -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C U V : Finset P}
  {x y z : P} {u v w : List P} {i j k m n : ℕ}

namespace Padding

omit [PartialOrder P] in
theorem letters (w : List P) :
    (w.map WithTop.some).toFinset = w.toFinset.image WithTop.some := by
  ext a
  simp

theorem mapped (w : List P) (S : Finset P) :
    Ext (S.image WithTop.some) (w.map WithTop.some) ↔ Ext S w := by
  have h : legal (w.map WithTop.some) ↔ legal w := by
    simp only [legal,List.pairwise_map,WithTop.coe_le_coe]
  exact ⟨fun hw => ⟨h.mp hw.ok,image_injective WithTop.coe_injective
    ((letters w).symm.trans hw.letters)⟩,
    fun hw => ⟨h.mpr hw.ok,(letters w).trans (congrArg _ hw.letters)⟩⟩

omit [PartialOrder P] in
theorem obtain_map {v : List (WithTop P)} (hv : ∀ a ∈ v, a ∈ S.image WithTop.some) :
    ∃ w : List P, w.map WithTop.some = v := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons a v ih =>
    obtain ⟨b,_,rfl⟩ := mem_image.mp (hv a (by simp))
    obtain ⟨w,rfl⟩ := ih fun c hc => hv c (List.mem_cons_of_mem _ hc)
    exact ⟨b::w,rfl⟩

omit [PartialOrder P] in
theorem index (x : P) (w : List P) :
    (w.map WithTop.some).idxOf (x : WithTop P) = w.idxOf x := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    rcases eq_or_ne y x with rfl|h
    · simp
    · rw [List.map_cons,List.idxOf_cons_ne _ (show (y : WithTop P) ≠ ↑x from fun e => h (WithTop.coe_injective e)),List.idxOf_cons_ne w h,ih]

theorem same (S : Finset P) (x y : P) :
    prob (S.image WithTop.some) (x : WithTop P) (y : WithTop P) = prob S x y := by
  symm
  apply av_transport (List.map WithTop.some)
  · exact fun w h => mem_orders.mpr ((mapped w S).mpr (mem_orders.mp h))
  · exact fun _ _ _ _ e => (List.map_injective_iff.mpr WithTop.coe_injective) e
  · intro w hw
    obtain ⟨u,rfl⟩ := obtain_map (S := S) (v := w) fun _ h => (mem_orders.mp hw).mem.mp h
    exact ⟨u,mem_orders.mpr ((mapped _ _).mp (mem_orders.mp hw)),rfl⟩
  · intro w _
    rw [index,index]

def grow (S : Finset P) := insert (⊤ : WithTop P) (S.image WithTop.some)

omit [PartialOrder P] in
theorem fresh (S : Finset P) : (⊤ : WithTop P) ∉ S.image WithTop.some := by
  simp

omit [PartialOrder P] in
theorem length (S : Finset P) : (grow S).card = S.card + 1 := by
  rw [grow,card_insert_of_notMem (fresh S),card_image_of_injective _ WithTop.coe_injective]

theorem separated_grow (h : separated S) : separated (grow S) := by
  apply separated.new_last _ (fresh S) (fun _ _ => le_top)
  intro x hx y hy hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [same,same]
  exact h a ha b hb (fun e => hn (e ▸ rfl))

theorem keep (h : available S x) : available (grow S) (x : WithTop P) := by
  refine ⟨mem_insert_of_mem (mem_image_of_mem _ h.1),?_⟩
  intro a ha he
  rcases mem_insert.mp ha with e|e
  · exact ((WithTop.coe_lt_top x).not_ge (e ▸ he)).elim
  obtain ⟨b,hb,rfl⟩ := mem_image.mp e
  exact congrArg WithTop.some (h.2 b hb (WithTop.coe_le_coe.mp he))

theorem more (h : Many S) : Many (grow S) := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  exact ⟨_,_,keep hx,keep hy,fun e => he (WithTop.coe_injective e)⟩

theorem enlarge (no : ∀ (Q : Type) [PartialOrder Q] [DecidableEq Q] (T : Finset Q),
    12 ≤ T.card → separated T → Many T → False)
    (h : separated S) (hm : Many S) (hn : 12 ≤ S.card + n) : False := by
  induction n generalizing P with
  | zero => exact no _ S hn h hm
  | succ n ih =>
    exact ih (separated_grow h) (more hm) (by rw [length];omega)

end Padding

theorem by_long_line (no : ∀ (Q : Type) [PartialOrder Q] [DecidableEq Q] (T : Finset Q)
    (L : Line T), 12 ≤ T.card → L.occurs 1 ∅ → False)
    (h : separated S) : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a := by
  apply comparison_of_no_many _ h
  intro T ht hm
  apply Padding.enlarge _ ht hm (show 12 ≤ T.card + 12 by omega)
  intro Q _ _ T hc ht hm
  obtain ⟨x,y,hx,hy,hne⟩ := hm
  obtain ⟨L⟩ := Line.exists_line ht ⟨x,hx.1⟩
  apply no Q T L hc
  obtain ⟨i,hi,rfl⟩ := L.onto hx.1
  obtain ⟨j,hj,rfl⟩ := L.onto hy.1
  rcases Nat.eq_zero_or_pos i with rfl|e
  · exact ⟨j,Nat.pos_of_ne_zero (fun e => hne (e ▸ rfl)),hj,(available_iff hy.1).mp hy⟩
  · exact ⟨i,e,hi,(available_iff hx.1).mp hx⟩

end Balance
end
end

/- Journey -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance.Exterior
open Balance.Matrix
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S I J H K A : Finset P} {x y : P} {u v w zs : List P}

structure Tariff (P : Type) where
  start : ℝ
  rate : Finset P → ℝ
  move : Finset P → P → ℝ
  take : Finset P → P → ℝ
  stop : Finset P → ℝ

def fare (f : Finset P → P → ℝ) : Finset P → List P → ℝ
  | _, [] => 0
  | J, x::u => f J x + fare f (insert x J) u

namespace Tariff
variable (t : Tariff P)

def named (J : Finset P) (x : P) := t.rate J + t.move J x

def bill (I : Finset P) : Bool → Finset P → List P → ℝ
  | a, J, [] => if a then -t.stop J else 0
  | a, J, x::w =>
    if x ∈ I then t.named J x - (if a then t.take J x else 0) + bill I a (insert x J) w
    else t.rate J - (if a then t.stop J else 0) + bill I false J w

def total (I : Finset P) (w : List P) := t.start + t.bill I true ∅ w

def travel (J H : Finset P) := ∑ w ∈ orders (H \ J), fare t.named J w
def tax (J H : Finset P) := ∑ w ∈ orders (H \ J), (fare t.take J w + t.stop H)

omit [PartialOrder P] in
theorem insert_finish (J : Finset P) (x : P) (u : List P) :
    insert x J ∪ u.toFinset = J ∪ (x::u).toFinset := by
  ext a
  simp only [mem_union,mem_insert,List.mem_toFinset,List.mem_cons]
  tauto

omit [PartialOrder P] in
theorem named_bill (hw : ∀ x ∈ w, x ∈ I) (a : Bool) (J : Finset P) :
    t.bill I a J w = fare t.named J w -
      (if a then fare t.take J w + t.stop (J ∪ w.toFinset) else 0) := by
  induction w generalizing J with
  | nil => cases a <;> simp [bill,fare]
  | cons x w ih =>
    rw [bill,ite_eq_left (hw x List.mem_cons_self),ih (fun z hz =>
      hw z (List.mem_cons_of_mem _ hz)),insert_finish,fare,fare]
    cases a <;> simp; ring

theorem start_total (hw : Ext H w) (hi : H ⊆ I) :
    t.total I w = t.start + fare t.named ∅ w - (fare t.take ∅ w + t.stop H) := by
  rw [total,t.named_bill (fun _ h => hi (hw.mem.mp h)),hw.letters,empty_union,ite_eq_left rfl]
  ring

omit [PartialOrder P] in
theorem finish_inside (J I : Finset P) (u : List P) (x : P) :
    (if x ∈ I then insert x J else J) ∪ (u.toFinset ∩ I) =
      J ∪ ((x::u).toFinset ∩ I) := by
  split
  · rename_i hx
    ext a
    by_cases h : a = x <;> simp [h,hx]
  · rename_i hx
    ext a
    by_cases h : a = x <;> simp [h,hx]

omit [PartialOrder P] in
theorem split_bill (hx : x ∉ I) (hv : ∀ y ∈ v, y ∈ I) (a : Bool) (J : Finset P) :
    let H := J ∪ (u.toFinset ∩ I)
    t.bill I a J (u ++ x :: v) =
      t.bill I a J u + t.rate H + fare t.named H v := by
  induction u generalizing J a with
  | nil =>
    cases a <;> simp [bill,hx,t.named_bill hv]; ring
  | cons y w ih =>
    dsimp only
    have hh := finish_inside J I w y
    rw [List.cons_append,bill,bill]
    by_cases hy : y ∈ I
    · rw [ite_eq_left hy] at hh
      rw [ite_eq_left hy,ite_eq_left hy,ih,hh]
      ring
    · rw [ite_eq_right hy] at hh
      rw [ite_eq_right hy,ite_eq_right hy,ih,hh]
      ring

omit [PartialOrder P] in
theorem split_total (hx : x ∉ I) (hv : ∀ y ∈ v, y ∈ I) (hu : u.toFinset ∩ I = J) :
    t.total I (u ++ x :: v) = t.total I u + t.rate J + fare t.named J v := by
  rw [total,total,t.split_bill hx hv,hu,empty_union]
  ring

end Tariff

end Balance.Exterior
end
end
