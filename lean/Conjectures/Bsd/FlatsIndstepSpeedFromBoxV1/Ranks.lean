import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Admin

/- Rank via strict lexicographic predecessor counts. Recover the permutation by a finite selector. -/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire


variable {n m : ℕ}

def invRanks (x : Fin n → Fin m) : Fin n → Fin n :=
  (Tuple.sort x).symm

def precedes (x : Fin n → Fin m) (i j : Fin n) :=
  x j < x i ∨ (x j = x i ∧ j < i)

lemma rankCount (x : Fin n → Fin m) (i : Fin n) :
    pop (precedes x i) = (invRanks x i).val := by
  let e := Tuple.sort x
  have mono : StrictMono (fun j => toLex (x (e j), e j)) :=
    (Tuple.eq_sort_iff' (f := x)).1 rfl
  rw [← Radix.pop_fin n _ (invRanks x i).isLt.le]
  symm
  refine Radix.pop_congr e ?_
  intro j
  change j < e.symm i ↔ _
  rw [← mono.lt_iff_lt]
  change toLex (x (e j), e j) < toLex (x (e (e.symm i)), e (e.symm i)) ↔ _
  rw [e.apply_symm_apply, Prod.Lex.toLex_lt_toLex]
  rfl

lemma invRanks_gates (c : Scale) (hn : n ≤ c.T) (hl : Nat.clog 2 n ≤ c.h)
    (hm : Nat.clog 2 m ≤ 8 * c.h) :
    Gates (@invRanks n m) (c.T ^ 4) := by
  have q := tallT c
  have hp := c.h_pos
  have unit : Nat.card (Fin n) * c.T ≤ c.T ^ 2 := by
    rw [Nat.card_fin, sq]
    exact Nat.mul_le_mul_right _ hn
  have count : 4096 * Nat.card (Fin n) * (1 + Nat.clog 2 (Nat.card (Fin n))) ≤ c.T ^ 2 := by
    rw [Nat.card_fin, mul_comm 4096, mul_assoc, sq]
    exact Nat.mul_le_mul hn (by omega)
  have costs (i : Fin n) : Cost (.own (Fin n → Fin m))
      (fun x => precedes x i) (Nat.card (Fin n) * c.T) := by
    apply Cost.piConst
    intro j
    have h := ((Cost.own (Fin n → Fin m)).eval j).pair ((Cost.own _).eval i)
    have t := h.map (RadixWire.Gates.fin_lt m)
    have a := h.map (Gates.eq_pin (α := Fin m))
    rw [width_fin] at a
    exact (t.orProp (a.andProp (Cost.const _ (j < i)))).le (by omega)
  have ranks : Cost (.own (Fin n → Fin m)) (@invRanks n m)
      (Nat.card (Fin n) * c.T ^ 3) := by
    apply Cost.piConst
    intro i
    have a := ((costs i).map pop_gates).le (Tsum c unit count (by decide : 2 < 3) (by decide))
    have b := a.congr (fun x => rankCount x i)
    exact RadixWire.Cost.fin (fun x => (invRanks x i).isLt) b
  refine ranks.le ?_
  rw [Nat.card_fin, pow_succ _ 3, mul_comm n]
  exact Nat.mul_le_mul_left _ hn

lemma chooseIndex {σ I α : Type} [Fintype I] [Bus α] [Finite (Bus.Pin α)]
    {D : Deck σ} {k : ℕ} (i₀ : I) (addr : σ → I) (x : σ → I → α)
    (matchCost : ∀ i, Cost D (fun s => addr s = i) k)
    (pins : ∀ i, Cost D (fun s => x s i) 0) :
    Cost D (fun s => x s (addr s)) (Nat.card I * (k + 4 * width α)) := by
  have aux (A : Finset I) :
      ∃ y, Cost D y (A.card * (k + 4 * width α)) ∧
        ∀ s, addr s ∈ A → y s = x s (addr s) := by
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨fun s => x s i₀, by simpa using pins i₀, by simp⟩
    | @insert i A hn ih =>
      obtain ⟨z,hz,h⟩ := ih
      refine ⟨_, ((matchCost i).itePin (pins i) hz).le ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hn, add_mul A.card 1, one_mul]
        omega
      · intro s hs
        split
        · next e => rw [e]
        · next e => exact h s ((Finset.mem_insert.mp hs).resolve_left e)
  obtain ⟨y,hy,h⟩ := aux Finset.univ
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hy
  exact hy.congr (fun s => h s (Finset.mem_univ _))

lemma invert_gates (c : Scale) (hn : n ≤ c.T) (hl : Nat.clog 2 n ≤ c.h) :
    Cost ((Deck.own (Fin n → Fin m)).add (@invRanks n m))
      (fun x : Fin n → Fin m => ⇑(Tuple.sort x)) (c.T ^ 3) := by
  let D := (Deck.own (Fin n → Fin m)).add (@invRanks n m)
  have h : Cost D (@invRanks n m) 0 := Cost.last _ _
  have ranks : Cost D (fun x : Fin n → Fin m => ⇑(Tuple.sort x))
      (Nat.card (Fin n) * c.T ^ 2) := by
    apply Cost.piConst
    intro j
    have e (i : Fin n) : Cost D (fun x => Tuple.sort x j = i) (2 * width (Fin n)) := by
      have q := ((Cost.const D j).pair (h.eval i)).map (Gates.eq_pin (α := Fin n))
      exact (q.congr (fun x => propext (Tuple.sort x).eq_symm_apply)).le (by omega)
    have u := chooseIndex j (fun x => Tuple.sort x j) (fun _ i => i) e (Cost.const D)
    refine u.le ?_
    rw [width_fin, Nat.card_fin, sq]
    have := tallT c
    exact Nat.mul_le_mul hn (by omega)
  refine ranks.le ?_
  rw [Nat.card_fin, pow_succ _ 2, mul_comm n]
  exact Nat.mul_le_mul_left _ hn

lemma order_gates (c : Scale) (hn : n ≤ c.T) (hl : Nat.clog 2 n ≤ c.h)
    (hm : Nat.clog 2 m ≤ 8 * c.h) :
    Gates (fun x : Fin n → Fin m => ⇑(Tuple.sort x)) (c.T ^ 5) := by
  have a := invRanks_gates c hn hl hm
  exact (a.bind (invert_gates c hn hl)).le (Tsum c le_rfl le_rfl (by decide) (by decide))

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
