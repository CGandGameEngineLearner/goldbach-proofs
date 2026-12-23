import Mathlib

/- Words -/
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

open Function
open scoped Classical

noncomputable section
namespace Balance

variable {P : Type} [PartialOrder P] [DecidableEq P]

def legal (w : List P) : Prop := w.Pairwise (fun a b => ¬ b ≤ a)

structure Ext (S : Finset P) (w : List P) : Prop where
  ok : legal w
  letters : w.toFinset = S

def orders (S : Finset P) : Finset (List P) :=
  S.toList.permutations.toFinset.filter legal

def Lower (S B : Finset P) : Prop :=
  B ⊆ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ B → x ≤ y → x ∈ B

def available (S : Finset P) (x : P) : Prop := x ∈ S ∧ ∀ y ∈ S, y ≤ x → y = x

def terminal (S : Finset P) (x : P) : Prop := x ∈ S ∧ ∀ y ∈ S, x ≤ y → y = x

variable {S B C : Finset P} {w u v : List P} {x y : P}

omit [DecidableEq P] in
theorem legal.nd (h : legal w) : w.Nodup :=
  h.imp (fun {_ _} hab e => hab (le_of_eq e.symm))

omit [DecidableEq P] in
theorem legal.append : legal (u ++ v) ↔
    legal u ∧ legal v ∧ ∀ a ∈ u, ∀ b ∈ v, ¬ b ≤ a := List.pairwise_append

omit [DecidableEq P] in
theorem legal.cons : legal (x :: w) ↔ (∀ y ∈ w, ¬ y ≤ x) ∧ legal w :=
  List.pairwise_cons

omit [DecidableEq P] in
theorem legal.sub (h : legal w) (hs : u.Sublist w) : legal u :=
  List.Pairwise.sublist hs h

namespace Ext

theorem nd (h : Ext S w) : w.Nodup := h.ok.nd

theorem mem (h : Ext S w) : x ∈ w ↔ x ∈ S := by
  rw [← h.letters,List.mem_toFinset]

theorem len (h : Ext S w) : w.length = S.card := by
  rw [← h.letters,List.toFinset_card_of_nodup h.nd]

theorem pos (h : Ext S w) (hx : x ∈ S) : w.idxOf x < w.length :=
  List.idxOf_lt_length_iff.mpr (h.mem.mpr hx)

theorem lt (h : Ext S w) (hx : x ∈ S) : w.idxOf x < S.card :=
  h.len ▸ h.pos hx

theorem inj (h : Ext S w) (hx : x ∈ S) : w.idxOf x = w.idxOf y ↔ x = y :=
  List.idxOf_inj (h.mem.mpr hx)

theorem at_index (h : Ext S w) {i : ℕ} (hi : i < w.length) : w.idxOf w[i] = i :=
  List.get_idxOf h.nd ⟨i,hi⟩

theorem letter (h : Ext S w) {i : ℕ} (hi : i < w.length) : w[i] ∈ S :=
  h.mem.mp (List.getElem_mem hi)

theorem respects (h : Ext S w) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) :
    w.idxOf x < w.idxOf y := by
  by_contra! hn
  have hl := lt_of_le_of_ne hn (fun e => hxy.ne ((h.inj hx).mp e.symm))
  have hh := List.pairwise_iff_getElem.mp h.ok _ _ (h.pos hy) (h.pos hx) hl
  rw [List.getElem_idxOf,List.getElem_idxOf] at hh
  exact hh hxy.le

theorem lt_forces (h : Ext S w) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : w.idxOf x < w.idxOf y) : ¬y ≤ x := by
  have hh := List.pairwise_iff_getElem.mp h.ok _ _ (h.pos hx) (h.pos hy) hxy
  rwa [List.getElem_idxOf,List.getElem_idxOf] at hh

theorem perm (hu : Ext S u) (hv : Ext S v) : u.Perm v :=
  (List.perm_ext_iff_of_nodup hu.nd hv.nd).mpr fun _ => hu.mem.trans hv.mem.symm

theorem eq (hu : Ext S u) (hv : Ext S v)
    (cmp : ∀ a ∈ S, ∀ b ∈ S, u.idxOf a < u.idxOf b → v.idxOf a < v.idxOf b) : u = v := by
  apply List.Perm.eq_of_pairwise (le := fun a b => v.idxOf a < v.idxOf b)
    (fun _ _ _ _ h h' => (h.not_gt h').elim) _ _ (hu.perm hv)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    exact cmp _ (hu.letter hi) _ (hu.letter hj) (by rwa [hu.at_index hi,hu.at_index hj])
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    rwa [hv.at_index hi,hv.at_index hj]

theorem prepend (hx : available S x) (hw : Ext (S.erase x) w) :
    Ext S (x :: w) := by
  constructor
  · refine legal.cons.mpr ⟨fun y hy hle => ?_,hw.ok⟩
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp (hw.mem.mp hy)
    exact hne (hx.2 y hmem hle)
  · rw [List.toFinset_cons,hw.letters,Finset.insert_erase hx.1]

theorem drop_head (h : Ext S (x :: w)) : available S x ∧ Ext (S.erase x) w := by
  obtain ⟨h0,h1⟩ := legal.cons.mp h.ok
  have hx := h.mem.mp List.mem_cons_self
  refine ⟨⟨hx,fun y hy hle => ?_⟩,h1,?_⟩
  · rcases List.mem_cons.mp (h.mem.mpr hy) with e|e
    · exact e
    · exact (h0 _ e hle).elim
  · ext a
    rw [List.mem_toFinset,Finset.mem_erase,← h.mem,List.mem_cons]
    exact ⟨fun ha => ⟨fun e => h0 _ ha (le_of_eq e), Or.inr ha⟩,
      fun ha => ha.2.resolve_left ha.1⟩

theorem append (hb : Lower S B) (hu : Ext B u) (hv : Ext (S \ B) v) :
    Ext S (u ++ v) := by
  refine ⟨legal.append.mpr ⟨hu.ok,hv.ok,?_⟩,?_⟩
  · intro a ha b hbb hle
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp (hv.mem.mp hbb)
    exact h2 (hb.2 h1 (hu.mem.mp ha) hle)
  · rw [List.toFinset_append,hu.letters,hv.letters,Finset.union_sdiff_of_subset hb.1]

theorem parts (h : Ext S (u ++ v)) :
    Lower S u.toFinset ∧ Ext u.toFinset u ∧ Ext (S \ u.toFinset) v := by
  obtain ⟨hu,hv,hc⟩ := legal.append.mp h.ok
  refine ⟨⟨fun a ha => ?_,fun a ha b hb hab => ?_⟩,⟨hu,rfl⟩,hv,?_⟩
  · exact h.mem.mp (List.mem_append_left _ (List.mem_toFinset.mp ha))
  · rcases List.mem_append.mp (h.mem.mpr ha) with hh|hh
    · exact List.mem_toFinset.mpr hh
    · exact (hc b (List.mem_toFinset.mp hb) a hh hab).elim
  · ext a
    rw [Finset.mem_sdiff,← h.mem,List.mem_append,List.mem_toFinset,List.mem_toFinset]
    exact ⟨fun ha => ⟨Or.inr ha,fun hu => hc _ hu _ ha le_rfl⟩,
      fun ha => ha.1.resolve_left ha.2⟩

end Ext

@[simp] theorem mem_orders : w ∈ orders S ↔ Ext S w := by
  rw [orders,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h',?_⟩
    ext a
    rw [List.mem_toFinset,h.mem_iff,Finset.mem_toList]
  · intro h
    refine ⟨(List.perm_ext_iff_of_nodup h.nd S.nodup_toList).mpr ?_,h.ok⟩
    intro a
    rw [h.mem,Finset.mem_toList]

theorem empty_ext : Ext (∅ : Finset P) [] := ⟨List.Pairwise.nil,rfl⟩

theorem exists_ext (S : Finset P) : ∃ w, Ext S w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · exact ⟨[],e.symm ▸ empty_ext⟩
    obtain ⟨x,hx,hmin⟩ := Finset.exists_minimal ne
    obtain ⟨w,hw⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
    exact ⟨x :: w, Ext.prepend ⟨hx,fun a ha hl => le_antisymm hl (hmin ha hl)⟩ hw⟩

theorem orders_nonempty (S : Finset P) : (orders S).Nonempty := by
  obtain ⟨w,hw⟩ := exists_ext S
  exact ⟨w,mem_orders.mpr hw⟩

theorem sorted_word (S : Finset P) {r : S → ℕ} (hr : Injective r)
    (hm : ∀ a b, a < b → r a < r b) :
    ∃ w, Ext S w ∧ ∀ a b : S, w.idxOf a.val < w.idxOf b.val → r a < r b := by
  let cmp (a b : S) := r a ≤ r b
  have : IsTrans S cmp := ⟨fun _ _ _ => le_trans⟩
  have : Std.Antisymm cmp := ⟨fun _ _ h h' => hr (le_antisymm h h')⟩
  have : Std.Total cmp := ⟨fun _ _ => le_total _ _⟩
  let l := (Finset.univ : Finset S).sort cmp
  have hs : l.Pairwise (fun a b => r a < r b) := by
    have hn : l.Nodup := Finset.sort_nodup _ _
    have hm' : l.Pairwise cmp := Finset.pairwise_sort _ _
    exact (hm'.and hn).imp (fun h => lt_of_le_of_ne h.1 (fun e => h.2 (hr e)))
  let w := l.map (fun a : S => a.val)
  have he (x : P) : x ∈ w ↔ x ∈ S := by
    simp [w,l]
  have hpair : w.Pairwise (fun a b => ∀ (ha : a ∈ S) (hb : b ∈ S), r ⟨a,ha⟩ < r ⟨b,hb⟩) := by
    rw [List.pairwise_map]
    exact hs.imp (fun h _ _ => h)
  have hw : Ext S w := by
    constructor
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij hji
      have ai : w[i] ∈ S := (he _).mp (List.getElem_mem hi)
      have aj : w[j] ∈ S := (he _).mp (List.getElem_mem hj)
      have hh := List.pairwise_iff_getElem.mp hpair _ _ hi hj hij ai aj
      have hlt : w[j] < w[i] := hji.lt_of_ne (by
        intro e
        exact hh.ne (congrArg r (Subtype.ext e.symm)))
      exact hh.not_gt (hm ⟨_,aj⟩ ⟨_,ai⟩ hlt)
    · ext x;rw [List.mem_toFinset,he]
  refine ⟨w,hw,fun a b hab => ?_⟩
  have h := List.pairwise_iff_getElem.mp hpair _ _ (hw.pos a.2) (hw.pos b.2) hab
  rw [List.getElem_idxOf,List.getElem_idxOf] at h
  exact h a.2 b.2

end Balance
end
end

/- Averages -/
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

open Function
open scoped Classical

noncomputable section
namespace Balance

def hit (p : Prop) : ℝ := if p then 1 else 0

theorem hit_yes {p : Prop} (h : p) : hit p = 1 := ite_eq_left h

theorem hit_no {p : Prop} (h : ¬p) : hit p = 0 := ite_eq_right h

theorem hit_nonneg (p : Prop) : 0 ≤ hit p := by unfold hit;split <;> simp

theorem hit_le (p : Prop) : hit p ≤ 1 := by unfold hit;split <;> simp

theorem hit_mono {p q : Prop} (h : p → q) : hit p ≤ hit q := by
  by_cases hp : p
  · rw [hit_yes hp,hit_yes (h hp)]
  · rw [hit_no hp];exact hit_nonneg _

theorem hit_not (p : Prop) : hit (¬p) = 1 - hit p := by by_cases h : p <;> simp [hit,h]

theorem hit_and (p q : Prop) : hit (p ∧ q) = hit p * hit q := by
  by_cases h : p <;> simp [hit,h]

variable {α β : Type} {I : Finset α} {J : Finset β} {f g : α → ℝ} {p q : α → Prop}

theorem sum_hit (I : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ a ∈ I, hit (p a) = ((I.filter p).card : ℝ) := by
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : p a <;> simp [hit,h]

theorem sum_hit_mul (I : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ∑ a ∈ I, hit (p a) * f a = ∑ a ∈ I.filter p, f a := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : p a <;> simp [hit,h]

def av (I : Finset α) (f : α → ℝ) : ℝ := (∑ i ∈ I, f i) / I.card

theorem av_eq (I : Finset α) (f : α → ℝ) :
    (I.card : ℝ) * av I f = ∑ i ∈ I, f i := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.card_pos.ne')

theorem av_eq' (I : Finset α) (f : α → ℝ) :
    (∑ i ∈ I, f i) = (I.card : ℝ) * av I f := (av_eq _ _).symm

theorem av_congr (h : ∀ a ∈ I, f a = g a) : av I f = av I g := by
  rw [av,av,Finset.sum_congr rfl h]

theorem av_mono (h : ∀ a ∈ I, f a ≤ g a) : av I f ≤ av I g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem av_nonneg (h : ∀ a ∈ I, 0 ≤ f a) : 0 ≤ av I f :=
  div_nonneg (Finset.sum_nonneg h) (by positivity)

theorem av_const (h : I.Nonempty) (x : ℝ) : av I (fun _ => x) = x := by
  have h0 : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
  simp [av, nsmul_eq_mul,mul_comm _ x,h0]

theorem av_le {c : ℝ} (hn : I.Nonempty) (hf : ∀ a ∈ I, f a ≤ c) : av I f ≤ c :=
  (av_mono hf).trans_eq (av_const hn _)

theorem le_av {c : ℝ} (hn : I.Nonempty) (hf : ∀ a ∈ I, c ≤ f a) : c ≤ av I f :=
  (av_const hn c).symm.trans_le (av_mono hf)

theorem av_add (I : Finset α) (f g : α → ℝ) :
    av I (fun a => f a + g a) = av I f + av I g := by
  simp only [av,Finset.sum_add_distrib,add_div]

theorem av_sub (I : Finset α) (f g : α → ℝ) :
    av I (fun a => f a - g a) = av I f - av I g := by
  simp only [av,Finset.sum_sub_distrib,sub_div]

theorem av_smul (I : Finset α) (c : ℝ) (f : α → ℝ) :
    av I (fun a => c * f a) = c * av I f := by
  simp only [av,← Finset.mul_sum,mul_div_assoc]

theorem av_mul (I : Finset α) (f : α → ℝ) (c : ℝ) :
    av I (fun a => f a * c) = av I f * c := by
  simp only [av,← Finset.sum_mul,div_mul_eq_mul_div]

theorem av_div (I : Finset α) (f : α → ℝ) (c : ℝ) :
    av I (fun a => f a / c) = av I f / c := by
  simp only [div_eq_mul_inv,av_mul]

theorem av_sum (I : Finset α) (J : Finset β) (f : α → β → ℝ) :
    av I (fun a => ∑ b ∈ J, f a b) = ∑ b ∈ J, av I (fun a => f a b) := by
  simp only [av];rw [Finset.sum_comm,Finset.sum_div]

theorem av_hit (I : Finset α) (p : α → Prop) [DecidablePred p] :
    av I (fun a => hit (p a)) = ((I.filter p).card : ℝ) / I.card := by
  rw [av,sum_hit]

theorem av_filter (I : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    av I (fun a => hit (p a) * f a) = av I (fun a => hit (p a)) * av (I.filter p) f := by
  rw [av_hit,av,sum_hit_mul,div_mul_eq_mul_div,av_eq]

theorem av_transport {g : β → ℝ} (e : α → β) (maps : ∀ a ∈ I, e a ∈ J)
    (inj : ∀ a ∈ I, ∀ b ∈ I, e a = e b → a = b)
    (onto : ∀ b ∈ J, ∃ a, ∃ _ : a ∈ I, e a = b) (same : ∀ a ∈ I, f a = g (e a)) :
    av I f = av J g := by
  simp only [av]
  rw [Finset.card_bij (fun i _ => e i) maps inj onto,
      Finset.sum_bij (fun i _ => e i) maps inj onto same]

theorem av_prod (I : Finset α) (J : Finset β) (f : α × β → ℝ) :
    av (I ×ˢ J) f = av I (fun a => av J (fun b => f (a,b))) := by
  simp only [av,Finset.sum_product,Finset.card_product,Nat.cast_mul,← Finset.sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

variable {P : Type} [PartialOrder P] [DecidableEq P]

def prob (S : Finset P) (x y : P) := av (orders S) (fun w => hit (w.idxOf x < w.idxOf y))
def rank (w : List P) (x : P) : ℝ := (w.idxOf x : ℝ) + 1
def mean (S : Finset P) (x : P) := av (orders S) (fun w => rank w x)
def chance (S : Finset P) (x : P) := av (orders S) (fun w => hit (w.idxOf x = 0))
def separated (S : Finset P) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → prob S x y < 1/3 ∨ prob S y x < 1/3

variable {S : Finset P} {x y : P}

theorem prob_add (hx : x ∈ S) (hne : x ≠ y) : prob S x y + prob S y x = 1 := by
  rw [prob,prob,← av_add,← av_const (orders_nonempty S) 1]
  apply av_congr
  intro w hw
  have h : w.idxOf x ≠ w.idxOf y := ((mem_orders.mp hw).inj hx).not.mpr hne
  rcases h.lt_or_gt with e|e
  · rw [hit_yes e,hit_no e.not_gt,add_zero]
  · rw [hit_no e.not_gt,hit_yes e,zero_add]

theorem prob_nonneg (S : Finset P) (x y : P) : 0 ≤ prob S x y :=
  av_nonneg fun _ _ => hit_nonneg _

theorem prob_certain (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : prob S x y = 1 := by
  unfold prob
  exact (av_congr (fun _ hw => hit_yes ((mem_orders.mp hw).respects hx hy h))).trans
    (av_const (orders_nonempty S) 1)

theorem one_le_mean (_hx : x ∈ S) : 1 ≤ mean S x :=
  le_av (orders_nonempty S) (fun _ _ => le_add_of_nonneg_left (by positivity))

theorem mean_le_card (hx : x ∈ S) : mean S x ≤ S.card := by
  apply av_le (orders_nonempty S)
  intro w hw
  unfold rank
  exact_mod_cast Nat.succ_le_of_lt ((mem_orders.mp hw).lt hx)

end Balance
end
end

/- Chamber -/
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

open MeasureTheory Set Function
open scoped Classical

noncomputable section
namespace RankSection

variable {ι : Type} [Fintype ι]

theorem enumerate {β : Type} [LinearOrder β] {p : ι → β} (hp : Injective p) :
    ∃ e : ι ≃ Fin (Fintype.card ι), ∀ i j, e i < e j ↔ p i < p j := by
  let := LinearOrder.lift' p hp
  let e := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  exact ⟨e.toEquiv, fun i j => e.lt_iff_lt⟩

theorem align {β γ : Type} [LinearOrder β] [LinearOrder γ]
    {p : ι → β} {z : ι → γ} (hp : Injective p) (hz : Injective z) :
    ∃ σ : Equiv.Perm ι, ∀ i j, p i < p j ↔ z (σ i) < z (σ j) := by
  obtain ⟨a,ha⟩ := enumerate hp
  obtain ⟨b,hb⟩ := enumerate hz
  refine ⟨a.trans b.symm, fun i j => ?_⟩
  rw [← ha, ← hb]
  simp

theorem alignment_unique {β γ : Type} [LinearOrder β] [LinearOrder γ]
    {p : ι → β} {z : ι → γ} (hp : Injective p) (hz : Injective z)
    {σ τ : Equiv.Perm ι}
    (hs : ∀ i j, p i < p j → z (σ i) ≤ z (σ j))
    (ht : ∀ i j, p i < p j → z (τ i) ≤ z (τ j)) : σ = τ := by
  let := LinearOrder.lift' p hp
  have mono : StrictMono (fun i => τ.symm (σ i)) := by
    intro i j h
    have hh : p i < p j := h
    by_contra! e
    have e' : p (τ.symm (σ j)) < p (τ.symm (σ i)) :=
      lt_of_le_of_ne e (fun he => h.ne (σ.injective (τ.symm.injective (hp he))).symm)
    have h' := ht _ _ e'
    simp only [Equiv.apply_symm_apply] at h'
    exact h.ne (σ.injective (hz (le_antisymm (hs _ _ hh) h')))
  ext i
  have hh : τ.symm (σ i) = i := mono.apply_eq
  exact τ.symm_apply_eq.mp hh

theorem ae_ne_shift {i j : ι} (h : i ≠ j) (c : ℝ) :
    ∀ᵐ z : ι → ℝ ∂volume, z i ≠ z j + c := by
  let l : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j
  have hk : LinearMap.ker l ≠ ⊤ := by
    intro hk
    have hh : Pi.single i (1 : ℝ) ∈ LinearMap.ker l := by rw [hk]; trivial
    rw [LinearMap.mem_ker] at hh
    simp [l,h.symm] at hh
  let v : ι → ℝ := Pi.single i (-c)
  have hnull := (volume : Measure (ι → ℝ)).addHaar_submodule _ hk
  rw [← measure_preimage_add_right _ v] at hnull
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro z hz
  rw [Set.mem_ofPred_eq,not_not] at hz
  change z + v ∈ LinearMap.ker l
  rw [LinearMap.mem_ker]
  simp [l,v,h.symm,hz]

theorem ae_injective : ∀ᵐ z : ι → ℝ ∂volume, Injective z := by
  suffices ∀ᵐ z : ι → ℝ ∂volume, ∀ i j, i ≠ j → z i ≠ z j by
    filter_upwards [this] with z hz i j h
    exact by_contra fun hn => hz i j hn h
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i = j
  · simp [h]
  · filter_upwards [ae_ne_shift h 0] with z hz _
    simpa using hz

def ordered (p : ι → ℕ) (t : ℝ) : Set (ι → ℝ) :=
  {z | (∀ i, 0 ≤ z i ∧ z i ≤ t) ∧ ∀ i j, p i < p j → z i ≤ z j}

omit [Fintype ι] in
theorem ordered_compact (p : ι → ℕ) (t : ℝ) : IsCompact (ordered p t) := by
  have hc : IsClosed (ordered p t) := by
    simp only [ordered, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) (continuous_apply j))
  exact (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => t)).of_isClosed_subset hc
    fun _ h => ⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩

theorem measure_partition {α δ : Type} [MeasurableSpace α] {μ : Measure α}
    {I : Finset δ} {C : δ → Set α} {S : Set α}
    (hC : ∀ i ∈ I, MeasurableSet (C i)) (hf : ∀ i ∈ I, μ (C i) ≠ ⊤)
    (h : ∀ᵐ z ∂μ, (z ∈ S ↔ ∃ i ∈ I, z ∈ C i) ∧
      ∀ i ∈ I, ∀ j ∈ I, z ∈ C i → z ∈ C j → i = j) :
    μ.real S = ∑ i ∈ I, μ.real (C i) := by
  have hd : (I : Set δ).Pairwise (Function.onFun (AEDisjoint μ) C) := by
    intro i hi j hj hij
    change μ (C i ∩ C j) = 0
    have hv : ∀ᵐ z ∂μ, z ∉ C i ∩ C j := by
      filter_upwards [h] with z hz hmem
      exact hij (hz.2 i hi j hj hmem.1 hmem.2)
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hv
  rw [← measureReal_biUnion_finset₀ hd (fun i hi => (hC i hi).nullMeasurableSet) hf]
  apply measureReal_congr
  filter_upwards [h] with z hz
  simpa only [mem_iUnion, exists_prop] using hz.1

theorem volume_ordered {p : ι → ℕ} (hp : Injective p) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (ordered p t) = t ^ Fintype.card ι / (Fintype.card ι).factorial := by
  let A : Set (ι → ℝ) := Icc 0 (fun _ => t)
  let R (σ : Equiv.Perm ι) := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ.symm
  let C (σ : Equiv.Perm ι) := R σ ⁻¹' ordered p t
  have hR (σ : Equiv.Perm ι) (z : ι → ℝ) (i : ι) : R σ z i = z (σ i) := by
    have := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ) z (σ i)
    simpa [R] using this
  have hV (σ : Equiv.Perm ι) : volume (C σ) = volume (ordered p t) :=
    (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) σ.symm).measure_preimage_equiv _
  have ha : volume.real A = ∑ σ : Equiv.Perm ι, volume.real (C σ) := by
    apply measure_partition
    · exact fun σ _ => (R σ).measurable ((ordered_compact p t).isClosed.measurableSet)
    · exact fun σ _ => by rw [hV]; exact (ordered_compact p t).measure_lt_top.ne
    · filter_upwards [ae_injective] with z hz
      simp only [C, mem_preimage, ordered, mem_ofPred_eq, hR, Finset.mem_univ, true_and,
        forall_const]
      constructor
      · constructor
        · intro h
          obtain ⟨σ,hs⟩ := align hp hz
          exact ⟨σ, fun i => ⟨h.1 _,h.2 _⟩, fun i j hij => ((hs i j).mp hij).le⟩
        · rintro ⟨σ,h,_⟩
          have hall : ∀ i, 0 ≤ z i ∧ z i ≤ t := σ.surjective.forall.mpr h
          exact ⟨fun i => (hall i).1, fun i => (hall i).2⟩
      · exact fun σ τ hs ht => alignment_unique hp hz hs.2 ht.2
  have hv : volume.real A = t ^ Fintype.card ι := by
    unfold A
    rw [measureReal_def, Real.volume_Icc_pi_toReal (a := (0 : ι → ℝ)) (b := fun _ => t) (fun _ => ht)]
    simp
  have hr : ∀ σ, volume.real (C σ) = volume.real (ordered p t) :=
    fun σ => congrArg ENNReal.toReal (hV σ)
  rw [hv] at ha
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at ha
  exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact ha.symm)

end RankSection
end
end

/- Coordinates -/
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

open MeasureTheory Set Function
open scoped Classical

noncomputable section
namespace RankSection

structure Deletion (α ι : Type) where
  x : α
  y : α
  diff : x ≠ y
  label : ι → α
  idx : α → ι
  away : ∀ i, label i ≠ y
  back : ∀ {a}, a ≠ y → label (idx a) = a
  left : LeftInverse idx label

variable {α ι : Type}

def dropped {x y : α} (h : x ≠ y) (e : ι ≃ {a : α // a ≠ y}) :
    Deletion α ι where
  x := x
  y := y
  diff := h
  label i := (e i).1
  idx a := if ha : a ≠ y then e.symm ⟨a,ha⟩ else e.symm ⟨x,h⟩
  away i := (e i).2
  back := by intro a ha; simp [ha]
  left := by intro i; simp [(e i).2]

namespace Deletion

variable (D : Deletion α ι)

def fill (t : ℝ) (v : ι → ℝ) (a : α) :=
  if a = D.y then v (D.idx D.x) + t else v (D.idx a)

@[simp] theorem at_x (t : ℝ) (v : ι → ℝ) :
    D.fill t v D.x = v (D.idx D.x) := ite_eq_right D.diff

@[simp] theorem at_y (t : ℝ) (v : ι → ℝ) :
    D.fill t v D.y = v (D.idx D.x) + t := ite_eq_left rfl

@[simp] theorem at_label (t : ℝ) (v : ι → ℝ) (i : ι) :
    D.fill t v (D.label i) = v i := by
  rw [fill, ite_eq_right (D.away i), D.left i]

theorem restore {t : ℝ} {w : α → ℝ} (h : w D.y = w D.x + t) :
    D.fill t (w ∘ D.label) = w := by
  funext a
  by_cases ha : a = D.y
  · rw [ha, at_y, comp_apply, D.back D.diff, h]
  · rw [fill, ite_eq_right ha, comp_apply, D.back ha]

theorem fill_add (t s : ℝ) (v w : ι → ℝ) :
    D.fill (t+s) (v+w) = D.fill t v + D.fill s w := by
  ext a
  simp only [fill, Pi.add_apply]
  split <;> ring

theorem fill_smul (r t : ℝ) (v : ι → ℝ) :
    D.fill (r*t) (r • v) = r • D.fill t v := by
  ext a
  simp only [fill, Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem continuous_fill (t : ℝ) (a : α) : Continuous (fun v => D.fill t v a) := by
  unfold fill
  split <;> fun_prop

def slice (R : α → α → Prop) (u t : ℝ) : Set (ι → ℝ) :=
  {v | (∀ a, 0 ≤ D.fill t v a ∧ D.fill t v a ≤ u+t) ∧
       ∀ a b, R a b → D.fill t v a ≤ D.fill t v b}

theorem slice_closed (R : α → α → Prop) (u t : ℝ) : IsClosed (D.slice R u t) := by
  simp only [slice, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => (isClosed_le continuous_const (D.continuous_fill t i)).inter
    (isClosed_le (D.continuous_fill t i) continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (D.continuous_fill t i) (D.continuous_fill t j))

theorem slice_compact [Fintype ι] (R : α → α → Prop) (u t : ℝ) :
    IsCompact (D.slice R u t) := by
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => u+t)).of_isClosed_subset
    (D.slice_closed R u t)
  intro v hv
  have hh (i : ι) : 0 ≤ v i ∧ v i ≤ u+t := by simpa using hv.1 (D.label i)
  exact ⟨fun i => (hh i).1, fun i => (hh i).2⟩

theorem slice_mono {R R' : α → α → Prop} {u t : ℝ}
    (h : ∀ a b, R a b → R' a b) : D.slice R' u t ⊆ D.slice R u t :=
  fun _ hv => ⟨hv.1,fun i j hij => hv.2 _ _ (h i j hij)⟩

theorem slice_convex (R : α → α → Prop) (u t : ℝ) : Convex ℝ (D.slice R u t) := by
  intro v hv w hw a b ha hb hab
  have eq : D.fill t (a • v + b • w) = a • D.fill t v + b • D.fill t w := by
    rw [← D.fill_smul, ← D.fill_smul, ← D.fill_add, ← add_mul, hab, one_mul]
  constructor
  · intro i
    rw [eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hv.1 i).1) (mul_nonneg hb (hw.1 i).1), ?_⟩
    simpa only [← add_mul, hab, one_mul] using add_le_add
      (mul_le_mul_of_nonneg_left (hv.1 i).2 ha) (mul_le_mul_of_nonneg_left (hw.1 i).2 hb)
  · intro i j hij
    rw [eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hv.2 i j hij) ha)
      (mul_le_mul_of_nonneg_left (hw.2 i j hij) hb)

theorem generic [Fintype ι] (t : ℝ) :
    ∀ᵐ v : ι → ℝ ∂volume, ∀ a b, a ≠ b → D.fill t v a = D.fill t v b →
      (a = D.x ∧ b = D.y) ∨ (a = D.y ∧ b = D.x) := by
  have ha : ∀ᵐ v : ι → ℝ ∂volume, ∀ i, i ≠ D.idx D.x → v i ≠ v (D.idx D.x) + t := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases he : i = D.idx D.x
    · simp [he]
    · filter_upwards [ae_ne_shift he t] with v hv _
      exact hv
  filter_upwards [ha, ae_injective] with v hv inj a b h he
  have hkey {c d : α} (hc : c ≠ D.y) (hd : d ≠ D.y) (hk : D.idx c = D.idx d) : c = d := by
    simpa only [D.back hc, D.back hd] using congrArg D.label hk
  by_cases h1 : a = D.y
  · have h2 : b ≠ D.y := h.symm.trans_eq h1
    rw [h1, at_y, fill, ite_eq_right h2] at he
    exact Or.inr ⟨h1,hkey h2 D.diff (by_contra fun hn => hv _ hn he.symm)⟩
  by_cases h2 : b = D.y
  · rw [h2, at_y, fill, ite_eq_right h1] at he
    exact Or.inl ⟨hkey h1 D.diff (by_contra fun hn => hv _ hn he),h2⟩
  rw [fill, ite_eq_right h1, fill, ite_eq_right h2] at he
  exact (h (hkey h1 h2 (inj he))).elim

end Deletion
end RankSection
end
end

/- SliceSplit -/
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

open MeasureTheory Set Function
open scoped Classical

noncomputable section
namespace RankSection.Deletion

variable {α ι : Type} (D : Deletion α ι)

def middle (p : α → ℕ) (i : ι) := p D.x < p (D.label i) ∧ p (D.label i) < p D.y

def flatten (p : α → ℕ) (t : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  if D.middle p i then v i - v (D.idx D.x)
  else if p D.y < p (D.label i) then v i - t else v i

def pieces (p : α → ℕ) (u t : ℝ) : Set (ι → ℝ) :=
  {w | (∀ i, D.middle p i → 0 ≤ w i ∧ w i ≤ t) ∧
       (∀ i, ¬D.middle p i → 0 ≤ w i ∧ w i ≤ u) ∧
       (∀ i j, (D.middle p i ↔ D.middle p j) → p (D.label i) < p (D.label j) → w i ≤ w j)}

variable {D} {p : α → ℕ} {u t : ℝ} {v : ι → ℝ}

theorem split_forward (hp : Injective p) (_h : p D.x < p D.y)
    (hv : v ∈ D.slice (fun a b => p a < p b) u t) :
    D.flatten p t v ∈ D.pieces p u t := by
  let i0 := D.idx D.x
  have he : D.label i0 = D.x := D.back D.diff
  have hb (i : ι) : 0 ≤ v i ∧ v i ≤ u+t := by simpa using hv.1 (D.label i)
  have hy (i : ι) : p (D.label i) ≠ p D.y := fun heq => D.away i (hp heq)
  have hl (i : ι) (hi : p (D.label i) < p D.y) : v i ≤ v i0 + t := by
    simpa only [at_label,at_y] using hv.2 (D.label i) D.y hi
  have hr (i : ι) (hi : p D.y < p (D.label i)) : v i0 + t ≤ v i := by
    simpa only [at_label,at_y] using hv.2 D.y (D.label i) hi
  have hm (i j : ι) (hij : p (D.label i) ≤ p (D.label j)) : v i ≤ v j := by
    rcases hij.eq_or_lt with e|l
    · exact (congrArg v (D.left.injective (hp e))).le
    · simpa using hv.2 _ _ l
  have hh : v i0 ≤ u := by linarith only [hv.1 D.y, D.at_y t v]
  have hz : 0 ≤ v i0 := (hb i0).1
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij ho => ?_⟩
  · rw [flatten, ite_eq_left hi]
    exact ⟨sub_nonneg.mpr (hm _ _ (by rw [he]; exact hi.1.le)),
      sub_le_iff_le_add'.mpr (hl i hi.2)⟩
  · rw [flatten, ite_eq_right hi]
    split
    · rename_i hgt
      constructor <;> linarith only [hr i hgt,hb i,hz]
    · rename_i hle
      have hf : p (D.label i) ≤ p D.x := by
        unfold middle at hi
        have := hy i
        omega
      exact ⟨(hb i).1,(hm i i0 (by rw [he]; exact hf)).trans hh⟩
  · by_cases hi : D.middle p i
    · rw [flatten, flatten, ite_eq_left hi, ite_eq_left (hij.mp hi)]
      exact sub_le_sub_right (hm i j ho.le) _
    have hj := mt hij.mpr hi
    rw [flatten,flatten,ite_eq_right hi, ite_eq_right hj]
    by_cases hi' : p D.y < p (D.label i)
    · rw [ite_eq_left hi',ite_eq_left (hi'.trans ho)]
      exact sub_le_sub_right (hm i j ho.le) _
    rw [ite_eq_right hi']
    split
    · rename_i hj'
      have hix : p (D.label i) ≤ p D.x := by
        unfold middle at hi
        have := hy i
        omega
      exact (hm i i0 (by rw [he]; exact hix)).trans (le_sub_iff_add_le.mpr (hr j hj'))
    · exact hm i j ho.le

theorem split_backward (hp : Injective p) (h : p D.x < p D.y) (ht : 0 ≤ t)
    (hw : D.flatten p t v ∈ D.pieces p u t) :
    v ∈ D.slice (fun a b => p a < p b) u t := by
  let i0 := D.idx D.x
  have he : D.label i0 = D.x := D.back D.diff
  have hn : ¬D.middle p i0 := by simp [middle,he]
  have e0 : D.flatten p t v i0 = v i0 := by rw [flatten,ite_eq_right hn,he,ite_eq_right h.not_gt]
  have h0 : 0 ≤ v i0 ∧ v i0 ≤ u := e0 ▸ hw.2.1 i0 hn
  have hc (i : ι) :
      (p (D.label i) ≤ p D.x ∧ 0 ≤ v i ∧ v i ≤ v i0) ∨
      (D.middle p i ∧ v i0 ≤ v i ∧ v i ≤ v i0 + t) ∨
      (p D.y < p (D.label i) ∧ v i0 + t ≤ v i ∧ v i ≤ u+t) := by
    have hi : p (D.label i) ≠ p D.y := fun e => D.away i (hp e)
    by_cases hm : D.middle p i
    · have := hw.1 i hm
      rw [flatten,ite_eq_left hm] at this
      exact Or.inr (Or.inl ⟨hm,sub_nonneg.mp this.1,sub_le_iff_le_add'.mp this.2⟩)
    have hb := hw.2.1 i hm
    rw [flatten, ite_eq_right hm] at hb
    by_cases hgt : p D.y < p (D.label i)
    · have hcmp := hw.2.2 i0 i (iff_of_false hn hm) (by rw [he]; exact h.trans hgt)
      rw [e0,flatten,ite_eq_right hm,ite_eq_left hgt] at hcmp
      rw [ite_eq_left hgt] at hb
      exact Or.inr (Or.inr ⟨hgt,le_sub_iff_add_le.mp hcmp,sub_le_iff_le_add.mp hb.2⟩)
    rw [ite_eq_right hgt] at hb
    have hix : p (D.label i) ≤ p D.x := by unfold middle at hm; omega
    refine Or.inl ⟨hix,hb.1,?_⟩
    rcases hix.eq_or_lt with e|l
    · rw [show i = i0 from D.left.injective (by rw [he];exact hp e)]
    have hcmp := hw.2.2 i i0 (iff_of_false hm hn) (by rw [he];exact l)
    rwa [e0,flatten,ite_eq_right hm,ite_eq_right hgt] at hcmp
  have hle (i j : ι) (hij : p (D.label i) < p (D.label j)) : v i ≤ v j := by
    have hh := hw.2.2 i j
    unfold flatten at hh
    have ha := hc i
    have hb := hc j
    unfold middle at *
    grind
  constructor
  · intro a
    by_cases ha : a = D.y
    · rw [ha,at_y]
      exact ⟨add_nonneg h0.1 ht, add_le_add_left h0.2 _⟩
    rw [← D.back ha,at_label]
    rcases hc (D.idx a) with hh|hh|hh <;> constructor <;> linarith only [hh,h0,ht]
  · intro a b hab
    by_cases ha : a = D.y
    · subst a
      have hb : b ≠ D.y := fun e => hab.ne (congrArg p e.symm)
      rw [at_y, ← D.back hb,at_label]
      have hx := hc (D.idx b)
      unfold middle at hx
      rw [D.back hb] at hx
      change v i0 + t ≤ _
      grind
    by_cases hb : b = D.y
    · subst b
      rw [at_y, ← D.back ha,at_label]
      have hx := hc (D.idx a)
      unfold middle at hx
      rw [D.back ha] at hx
      change _ ≤ v i0 + t
      grind
    rw [← D.back ha,← D.back hb,at_label,at_label]
    exact hle _ _ (by rwa [D.back ha,D.back hb])

theorem slice_partition (hp : Injective p) (h : p D.x < p D.y) (ht : 0 ≤ t) :
    D.slice (fun a b => p a < p b) u t = D.flatten p t ⁻¹' D.pieces p u t := by
  ext v
  exact ⟨split_forward hp h,split_backward hp h ht⟩

end RankSection.Deletion
end
end

/- SliceVolume -/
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

open MeasureTheory Set Function
open scoped Classical

noncomputable section
namespace RankSection.Deletion

variable {α ι : Type} [Fintype ι] (D : Deletion α ι) (p : α → ℕ)

theorem measure_flatten (t : ℝ) (s : Set (ι → ℝ)) :
    volume (D.flatten p t ⁻¹' s) = volume s := by
  let v : ι → ℝ := fun i => if D.middle p i then -1 else 0
  let w : ι → ℝ := fun i => if p D.y < p (D.label i) then -t else 0
  let f : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (D.idx D.x)
  let T := LinearMap.transvection f v
  have he : D.flatten p t = (fun z => z + w) ∘ T := by
    ext z i
    change D.flatten p t z i = (z i + z (D.idx D.x) * v i) + w i
    simp only [flatten,v,w,middle]
    grind
  have hd : LinearMap.det T = 1 := by
    rw [LinearMap.transvection.det]
    change 1 + v (D.idx D.x) = 1
    simp [v,middle,D.back D.diff]
  have hn : LinearMap.det T ≠ 0 := by rw [hd]; exact one_ne_zero
  rw [he, preimage_comp, Measure.addHaar_preimage_linearMap _ hn,hd,
    measure_preimage_add_right]
  simp

def countIn : ℕ := Fintype.card {i // D.middle p i}
def countOut : ℕ := Fintype.card {i // ¬D.middle p i}

theorem total : D.countIn p + D.countOut p = Fintype.card ι := by
  simpa only [countIn,countOut,Fintype.card_sum] using
    Fintype.card_congr (Equiv.sumCompl (D.middle p))

theorem volume_pieces (hp : Injective p) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    volume.real (D.pieces p u t) =
      (t ^ D.countIn p / (D.countIn p).factorial) *
        (u ^ D.countOut p / (D.countOut p).factorial) := by
  let A : {i // D.middle p i} → ℕ := fun i => p (D.label i)
  let B : {i // ¬D.middle p i} → ℕ := fun i => p (D.label i)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (D.middle p)
  have hi : Injective A := fun _ _ h => Subtype.ext (D.left.injective (hp h))
  have ho : Injective B := fun _ _ h => Subtype.ext (D.left.injective (hp h))
  have he : D.pieces p u t = e ⁻¹' (ordered A t ×ˢ ordered B u) := by
    ext w
    simp only [pieces, mem_ofPred_eq, mem_preimage, e, MeasurableEquiv.piEquivPiSubtypeProd_apply,
      Set.mem_prod, ordered, A, B]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨fun i => a _ i.2,fun i j => c _ _ (iff_of_true i.2 j.2)⟩,
        ⟨fun i => b _ i.2,fun i j => c _ _ (iff_of_false i.2 j.2)⟩⟩
    · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
      refine ⟨fun i hi => a ⟨i,hi⟩,fun i hi => c ⟨i,hi⟩,fun i j hij => ?_⟩
      by_cases hi : D.middle p i
      · exact b ⟨i,hi⟩ ⟨j,hij.mp hi⟩
      · exact d ⟨i,hi⟩ ⟨j,mt hij.mpr hi⟩
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piEquivPiSubtypeProd _ _
  rw [he,measureReal_def,hm.measure_preimage_equiv,Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul]
  exact congrArg₂ (· * ·) (volume_ordered hi ht) (volume_ordered ho hu)

theorem volume_rank (hp : Injective p) (h : p D.x < p D.y)
    {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    volume.real (D.slice (fun a b => p a < p b) u t) =
      (t ^ D.countIn p / (D.countIn p).factorial) *
        (u ^ D.countOut p / (D.countOut p).factorial) := by
  rw [slice_partition hp h ht, ← D.volume_pieces p hp hu ht]
  exact congrArg ENNReal.toReal (D.measure_flatten p t _)

end RankSection.Deletion
end
end

/- Tile -/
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

open MeasureTheory Set Function
open scoped Classical

noncomputable section
namespace RankSection
variable {α ι δ : Type}

structure Catalog (x y : α) (R : α → α → Prop) (I : Finset δ) (r : δ → α → ℕ) : Prop where
  inj : ∀ w ∈ I, Injective (r w)
  before : ∀ w ∈ I, r w x < r w y
  respects : ∀ w ∈ I, ∀ a b, R a b → r w a < r w b
  tight : ∀ w ∈ I, ∀ n, r w x < n → n < r w y → ∃ a, r w a = n
  unique : ∀ w ∈ I, ∀ v ∈ I, (∀ a b, r w a < r w b → r v a < r v b) → w = v
  all : ∀ p : α → ℕ, Injective p → p x < p y → (∀ a b, R a b → p a < p b) →
    ∃ w ∈ I, ∀ a b, r w a < r w b → p a < p b

namespace Deletion
variable {D : Deletion α ι} {R : α → α → Prop} {I : Finset δ} {r : δ → α → ℕ}
variable [Fintype ι] [Fintype α]

omit [Fintype α] in
theorem inner_count (C : Catalog D.x D.y R I r) {w : δ} (hw : w ∈ I) :
    D.countIn (r w) = r w D.y - r w D.x - 1 := by
  rw [countIn,Fintype.card_subtype,← Nat.card_Ioo]
  apply Finset.card_bij (fun i _ => r w (D.label i))
  · intro i hi
    exact Finset.mem_Ioo.mpr (Finset.mem_filter.mp hi).2
  · exact fun _ _ _ _ he => D.left.injective (C.inj w hw he)
  intro n hn
  obtain ⟨a,ha⟩ := C.tight w hw n (Finset.mem_Ioo.mp hn).1 (Finset.mem_Ioo.mp hn).2
  have hy : a ≠ D.y := fun he => (Finset.mem_Ioo.mp hn).2.ne (ha.symm.trans (congrArg _ he))
  refine ⟨D.idx a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by rw [D.back hy,ha]⟩
  unfold middle
  rw [D.back hy,ha]
  exact Finset.mem_Ioo.mp hn

omit [Fintype ι] in
theorem tile_cover (C : Catalog D.x D.y R I r) (hn : I.Nonempty) {u t : ℝ} (ht : 0 ≤ t)
    (v : ι → ℝ) :
    v ∈ D.slice R u t ↔ ∃ w ∈ I, v ∈ D.slice (fun a b => r w a < r w b) u t := by
  constructor
  · intro hv
    obtain ⟨k,hk⟩ := hn
    let f : α → Lex (ℝ × ℕ) := fun a => toLex (D.fill t v a, r k a)
    have hf : Injective f := fun _ _ he =>
      C.inj k hk (congrArg (fun z => (ofLex z).2) he)
    obtain ⟨e,he⟩ := enumerate hf
    let p (a : α) := (e a).val
    have hp : Injective p := fun _ _ h => e.injective (Fin.ext h)
    have hl (a b : α) (h : D.fill t v a ≤ D.fill t v b) (h' : r k a < r k b) : p a < p b := by
      apply (he a b).mpr
      exact Prod.Lex.lt_iff.mpr (h.lt_or_eq.imp_right fun h => ⟨h,h'⟩)
    have hxy : p D.x < p D.y :=
      hl _ _ (by rw [D.at_x,D.at_y];exact le_add_of_nonneg_right ht) (C.before k hk)
    obtain ⟨w,hw,hp'⟩ := C.all p hp hxy
      (fun a b hr => hl _ _ (hv.2 a b hr) (C.respects k hk _ _ hr))
    refine ⟨w,hw,hv.1,fun a b hab => ?_⟩
    have hh := Prod.Lex.lt_iff.mp ((he a b).mp (hp' a b hab))
    exact hh.elim (fun h => le_of_lt h) (fun h => le_of_eq h.1)
  · rintro ⟨w,hw,hv⟩
    exact D.slice_mono (C.respects w hw) hv

theorem tile_volume (C : Catalog D.x D.y R I r) (hn : I.Nonempty)
    {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    volume.real (D.slice R u t) = ∑ w ∈ I,
      (t ^ D.countIn (r w) / (D.countIn (r w)).factorial) *
      (u ^ D.countOut (r w) / (D.countOut (r w)).factorial) := by
  let tile (w : δ) := D.slice (fun a b => r w a < r w b) u t
  have h : volume.real (D.slice R u t) = ∑ w ∈ I, volume.real (tile w) := by
    apply measure_partition
    · exact fun w _ => (D.slice_compact _ _ _).isClosed.measurableSet
    · exact fun w _ => (D.slice_compact _ _ _).measure_lt_top.ne
    filter_upwards [D.generic t] with v hv
    refine ⟨tile_cover C hn ht v,fun i hi j hj h1 h2 => C.unique i hi j hj (fun a b hab => ?_)⟩
    by_contra! hba
    have hne : a ≠ b := fun h => hab.ne (congrArg _ h)
    have hb : r j b < r j a := lt_of_le_of_ne hba (fun e => hne (C.inj j hj e.symm))
    have he := le_antisymm (h1.2 _ _ hab) (h2.2 _ _ hb)
    rcases hv _ _ hne he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (C.before j hj).not_gt hb
    · exact (C.before i hi).not_gt hab
  exact h.trans (Finset.sum_congr rfl fun w hw =>
    D.volume_rank _ (C.inj w hw) (C.before w hw) hu ht)

end Deletion
end RankSection
end
end
