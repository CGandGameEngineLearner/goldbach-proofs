import Mathlib

namespace DASid
open Finset

variable {n m : ℕ} [NeZero n]

def cnt (g : Fin m × Fin m → ZMod n) (x : ℕ) : ℕ :=
  (univ.filter fun p => g p = (x : ZMod n)).card

theorem cnt_eq (g : Fin m × Fin m → ZMod n) (x : ℕ) :
    cnt g x = ∑ p, if g p = (x : ZMod n) then (1 : ℕ) else 0 := by
  simp [cnt]

theorem pairSum (g : Fin m × Fin m → ZMod n) (f : ℕ → ℕ) :
    ∑ x ∈ range n, cnt g x * f x = ∑ p, f (g p).val := by
  simp only [cnt_eq, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single_of_mem (g p).val (mem_range.mpr (ZMod.val_lt _))]
  · simp
  · intro x hx h
    apply if_neg
    intro e
    exact h (by rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hx)])

theorem total (g : Fin m × Fin m → ZMod n) :
    ∑ x ∈ range n, cnt g x = m ^ 2 := by
  simpa [pow_two] using pairSum g (fun _ => 1)

theorem shifted (g : Fin m × Fin m → ZMod n) (h : ℕ) :
    ∑ x ∈ range n, cnt g ((x+h) % n) = m ^ 2 := by
  rw [← total (fun p => g p - (h : ZMod n))]
  apply sum_congr rfl
  intro x _
  simp only [cnt, ZMod.natCast_mod, Nat.cast_add, sub_eq_iff_eq_add]

theorem corrForm (g : Fin m × Fin m → ZMod n) (h : ℕ) :
    ∑ x ∈ range n, cnt g x * cnt g ((x+h) % n) =
      ∑ r : (Fin m × Fin m) × (Fin m × Fin m),
        if g r.2 = g r.1 + (h : ZMod n) then (1 : ℕ) else 0 := by
  rw [pairSum g (fun x => cnt g ((x+h) % n))]
  simp only [Fintype.sum_prod_type, cnt_eq, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]

theorem corr (a : Fin m → ZMod n) (h : ℕ) :
    let v := cnt (fun p => a p.1 - a p.2)
    let w := cnt (fun p => a p.1 + a p.2)
    ∑ x ∈ range n, v x * v ((x+h) % n) = ∑ x ∈ range n, w x * w ((x+h) % n) := by
  intro v w
  dsimp only [v, w]
  rw [corrForm, corrForm]
  let e : ((Fin m × Fin m) × (Fin m × Fin m)) ≃ ((Fin m × Fin m) × (Fin m × Fin m)) :=
    { toFun := fun r => ((r.1.1, r.2.2), (r.2.1, r.1.2))
      invFun := fun r => ((r.1.1, r.2.2), (r.2.1, r.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  rintro ⟨⟨i, j⟩, l, k⟩
  change (if a l - a k = a i - a j + (h : ZMod n) then (1 : ℕ) else 0) =
    if a l + a j = a i + a k + (h : ZMod n) then 1 else 0
  have he : a l - a k = a i - a j + (h : ZMod n) ↔ a l + a j = a i + a k + (h : ZMod n) := by
    constructor <;> intro he <;> linear_combination he
  simp only [he]

end DASid


namespace DASid
open Finset

private theorem ordered {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l)
    (he : 2^i + 2^j = 2^k + 2^l) : i = k ∧ j = l := by
  have hm : StrictMono (fun i : ℕ => (2 : ℕ)^i) :=
    fun _ _ h => Nat.pow_lt_pow_right (by decide) h
  have hl : j = l := by
    rcases lt_trichotomy j l with h|h|h
    · have h1 : 2^i ≤ 2^j := hm.monotone hij
      have h2 : 2^(j+1) ≤ 2^l := hm.monotone h
      rw [pow_succ] at h2
      have : 0 < 2^k := by positivity
      omega
    · exact h
    · have h1 : 2^k ≤ 2^l := hm.monotone hkl
      have h2 : 2^(l+1) ≤ 2^j := hm.monotone h
      rw [pow_succ] at h2
      have : 0 < 2^i := by positivity
      omega
  rw [hl] at he
  exact ⟨hm.injective (Nat.add_right_cancel he), hl⟩

private theorem sid {i j k l : ℕ} (he : 2^i + 2^j = 2^k + 2^l) :
    i = k ∧ j = l ∨ i = l ∧ j = k := by
  rcases le_total i j with a|a <;> rcases le_total k l with b|b
  · exact .inl (ordered a b he)
  · rw [add_comm (2^k)] at he
    exact .inr (ordered a b he)
  · rw [add_comm (2^i)] at he
    exact .inr (ordered a b he).symm
  · rw [add_comm (2^i), add_comm (2^k)] at he
    exact .inl (ordered a b he).symm

theorem bounds (m : ℕ) :
    let n := 4*2^m+1
    let a : Fin m → ZMod n := fun i => ((2^i.val : ℕ) : ZMod n)
    let v := cnt (fun p => a p.1 - a p.2)
    let w := cnt (fun p => a p.1 + a p.2)
    v 0 = m ∧ (∀ x ∈ range n, x ≠ 0 → v x ≤ 1) ∧ (∀ x ∈ range n, w x ≤ 2) := by
  intro n a v w
  have hlt (i j : Fin m) : 2^i.val + 2^j.val < n := by
    have h1 := Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt
    have h2 := Nat.pow_lt_pow_right (by decide : 1 < 2) j.isLt
    dsimp only [n]
    omega
  have hs (i j k l : Fin m) (he : a i + a j = a k + a l) :
      i = k ∧ j = l ∨ i = l ∧ j = k := by
    dsimp only [a] at he
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (hlt i j), Nat.mod_eq_of_lt (hlt k l)] at he
    rcases sid he with ⟨h,g⟩|⟨h,g⟩
    · exact .inl ⟨Fin.ext h, Fin.ext g⟩
    · exact .inr ⟨Fin.ext h, Fin.ext g⟩
  have hin : Function.Injective a := by
    intro i j e
    rcases hs i i j j (by rw [e]) with h|h <;> exact h.1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [v]
    rw [cnt_eq, Fintype.sum_prod_type]
    simp [sub_eq_zero, hin.eq_iff]
  · intro x hx hn
    apply card_le_one_iff.mpr
    rintro ⟨i,j⟩ ⟨k,l⟩ hi hk
    have e1 : a i - a j = (x : ZMod n) := (mem_filter.mp hi).2
    have e2 : a k - a l = (x : ZMod n) := (mem_filter.mp hk).2
    rcases hs i l k j (by linear_combination e1 - e2) with ⟨r,s⟩|⟨r,s⟩
    · exact Prod.ext r s.symm
    · rw [r, sub_self] at e1
      have e := congrArg ZMod.val e1
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hx)] at e
      exact False.elim (hn e.symm)
  · intro x _
    let T := univ.filter fun p : Fin m × Fin m => a p.1 + a p.2 = (x : ZMod n)
    change T.card ≤ 2
    rcases T.eq_empty_or_nonempty with e | ⟨⟨i,j⟩,h⟩
    · simp [e]
    have sub : T ⊆ {(i,j), (j,i)} := by
      rintro ⟨k,l⟩ g
      have e1 : a i + a j = (x : ZMod n) := (mem_filter.mp h).2
      have e2 : a k + a l = (x : ZMod n) := (mem_filter.mp g).2
      rcases hs k l i j (e2.trans e1.symm) with ⟨r,s⟩|⟨r,s⟩ <;> simp [r,s]
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

end DASid
