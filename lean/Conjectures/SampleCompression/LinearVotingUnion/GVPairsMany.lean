import Mathlib

namespace GV.Pairs

open Finset

variable {P : Type} [LinearOrder P]

def Many (S : Finset P) (b : P → Bool) (n : ℕ) : Prop :=
  ∃ l r : Fin n → P,
    (∀ i, l i ∈ S ∧ r i ∈ S ∧ l i < r i ∧ b (l i) ≠ b (r i)) ∧
      ∀ i j, i < j → r i < l j

theorem many_card {S : Finset P} {b : P → Bool} {n : ℕ}
    (h : Many S b n) : n ≤ S.card := by
  obtain ⟨l,r,hp,hs⟩ := h
  have hm : StrictMono l := fun i j hij => (hp i).2.2.1.trans (hs i j hij)
  let g : Fin n → ↥S := fun i => ⟨l i,(hp i).1⟩
  have hg : Function.Injective g := fun _ _ hij => hm.injective (congrArg Subtype.val hij)
  simpa using Fintype.card_le_of_injective g hg

structure Slots (S W : Finset P) (b : P → Bool) (m : ℕ) where
  pt : Fin m → Bool → P
  mem : ∀ i v, pt i v ∈ S
  diff : ∀ i, b (pt i false) ≠ b (pt i true)
  sep : ∀ i j, i < j → ∀ v w, pt i v < pt j w
  clear : ∀ i x, x ∈ W → (∀ v, pt i v < x) ∨ (∀ v, x < pt i v)

theorem find_slots {S W : Finset P} {b : P → Bool} {n m : ℕ}
    (h : Many S b n) (hm : m + W.card ≤ n) : Nonempty (Slots S W b m) := by
  classical
  obtain ⟨l,r,hp,hs⟩ := h
  let bad := univ.filter (fun i => ∃ x ∈ W, l i ≤ x ∧ x ≤ r i)
  have hit : ∀ i : ↥bad, ∃ x : ↥W, l i ≤ x.val ∧ x.val ≤ r i := by
    intro i
    obtain ⟨x,hx,hx'⟩ := (mem_filter.mp i.property).2
    exact ⟨⟨x,hx⟩,hx'⟩
  choose g hg using hit
  have avoid {i j : ↥bad} (hij : i.val < j.val) : g i ≠ g j := by
    intro h
    have hlt := ((hg i).2.trans_lt (hs _ _ hij)).trans_le (hg j).1
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have hg' : Function.Injective g := by
    intro i j h
    rcases lt_trichotomy i.val j.val with hl|he|hr
    · exact (avoid hl h).elim
    · exact Subtype.ext he
    · exact (avoid hr h.symm).elim
  have hb : bad.card ≤ W.card := by simpa using Fintype.card_le_of_injective g hg'
  have hc : m ≤ badᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  let e := badᶜ.orderEmbOfCardLe hc
  let q (i : Fin m) (v : Bool) := if v then r (e i) else l (e i)
  have lo (i : Fin m) (v : Bool) : l (e i) ≤ q i v := by
    cases v
    · exact le_rfl
    · exact (hp _).2.2.1.le
  have hi (i : Fin m) (v : Bool) : q i v ≤ r (e i) := by
    cases v
    · exact (hp _).2.2.1.le
    · exact le_rfl
  refine ⟨⟨q, ?_, fun i => (hp (e i)).2.2.2, ?_, ?_⟩⟩
  · intro i v
    cases v
    · exact (hp _).1
    · exact (hp _).2.1
  · intro i j hij v w
    exact ((hi i v).trans_lt (hs _ _ (e.strictMono hij))).trans_le (lo j w)
  · intro i x hx
    by_cases hlt : r (e i) < x
    · exact Or.inl fun v => (hi i v).trans_lt hlt
    right
    have hgt : x < l (e i) := by
      by_contra! hge
      have he : e i ∉ bad := mem_compl.mp (orderEmbOfCardLe_mem _ hc i)
      exact he (mem_filter.mpr ⟨mem_univ _, x, hx, hge, le_of_not_gt hlt⟩)
    exact fun v => hgt.trans_le (lo i v)

end GV.Pairs
