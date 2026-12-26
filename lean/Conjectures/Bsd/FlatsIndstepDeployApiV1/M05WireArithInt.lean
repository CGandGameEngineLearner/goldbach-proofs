import Mathlib
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M04WireNat

/-!
`Nat` arithmetic (`mul`, `div`, `mod`, `sum`, `Fin` ops) and `Int` / `Signed` circuit cost rules.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Wire/{Arith,Int}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDeployApiV1

open Conjectures.Bsd.ShaFlatsIndstepV1

variable {σ α ι : Type} {D : Deck σ} {k l m n : ℕ}

lemma shield_eq (a : ℕ) : shield a = a :=
  (Classical.choice (show Nonempty { x // x = a } from ⟨⟨a, rfl⟩⟩)).property

namespace CostAux

section Arith
variable {x y : σ → ℕ} [Finite σ]

lemma bitloop [Bus α] (x : σ → ℕ) (f : σ → ℕ → α)
    (start : Cost D (fun s => f s 0) k)
    (step : ∀ i : ℕ, Cost (deckAdd D (fun s => f s (x s / 2 ^ i / 2)))
      (fun s => f s (x s / 2 ^ i)) l) :
    Cost D (fun s => f s (x s)) (k + span x * l) := by
  have h : ∀ j i : ℕ, span x ≤ j + i →
      Cost D (fun s => f s (x s / 2 ^ i)) (k + j * l) := by
    intro j; induction j with
    | zero =>
      intro i hi
      rw [zero_mul, add_zero]
      exact CostAux.congr start (fun s => by
        rw [Nat.div_eq_of_lt ((span_lt x s).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))])
    | succ j ih =>
      intro i hi
      rw [Nat.succ_mul, ← add_assoc]
      have h := ih (i + 1) (by omega)
      simp only [pow_succ, ← Nat.div_div_eq_div_mul] at h
      exact CostAux.bind h (step i)
  simpa using h (span x) 0 (by omega)

private lemma mul_rec (a b : ℕ) :
    2 ^ 1 * (a / 2 * b) + (if a.testBit 0 then b else 0) = a * b := by
  conv => rhs; rw [ALU.recLow a]
  unfold ALU.low
  cases a.testBit 0 <;> simp only [Nat.bit] <;> simp <;> ring

lemma mulNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s * y s)
      (k + l + span x * (shield 2048 * (1 + span x + span y))) := by
  apply bind₂ hx hy
  rw [← zero_add (span x * _)]
  let D2 := deckAdd (deckAdd D x) y
  have hx2 : Cost D2 x 0 := CostAux.weaken (CostAux.last D x) y
  have hy2 : Cost D2 y 0 := CostAux.last _ y
  refine bitloop x (fun s a => a * y s)
    (by simp only [zero_mul]; exact CostAux.const D2 0) ?_
  intro i
  let prev : σ → ℕ := fun s => x s / 2 ^ i / 2 * y s
  let D3 := deckAdd D2 prev
  have hprev : Cost D3 prev 0 := CostAux.last D2 prev
  have hx3 : Cost D3 x 0 := CostAux.weaken hx2 prev
  have hy3 : Cost D3 y 0 := CostAux.weaken hy2 prev
  have h2prev : Cost D3 (fun s => 2 ^ 1 * prev s) 0 :=
    CostAux.map hprev (GatesAux.twoMul 1)
  have hbit : Cost D3 (fun s => (x s / 2 ^ i).testBit 0 = true) 0 :=
    CostAux.map (CostAux.map (CostAux.map hx3 (GatesAux.divTwo i)) (GatesAux.testBit 0))
      GatesAux.true_eq
  have hite : Cost D3 (fun s => if (x s / 2 ^ i).testBit 0 = true then y s else 0)
      (4 * max (span y) (span (fun _ : σ => (0 : ℕ)))) :=
    CostAux.le (iteNat hbit hy3 (CostAux.const D3 0)) (by omega)
  have hadd := addNat h2prev hite
  have hsp_zero : span (fun _ : σ => (0 : ℕ)) ≤ 1 :=
    span_le_of_lt (b := 1) (fun _ => by decide)
  have hsp_ite : span (fun s => if (x s / 2 ^ i).testBit 0 = true then y s else 0) ≤ span y := by
    apply span_le_of_lt
    intro s; split
    · exact span_lt y s
    · exact pow_pos (by decide) _
  have hsp_prev : span (fun s => 2 ^ 1 * prev s) ≤ 1 + span x + span y := by
    apply span_le_of_lt
    intro s
    have h1 : x s / 2 ^ i / 2 < 2 ^ span x :=
      (Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt (span_lt x s))
    have h2 : y s < 2 ^ span y := span_lt y s
    have h3 : prev s < 2 ^ (span x + span y) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' h1 h2
    calc 2 ^ 1 * prev s < 2 ^ 1 * 2 ^ (span x + span y) := Nat.mul_lt_mul_of_pos_left h3 (by decide)
      _ = 2 ^ (1 + span x + span y) := by rw [← pow_add, add_assoc]
  have hle : (0 + (4 * max (span y) (span (fun _ : σ => (0 : ℕ)))) +
      16 * max (span (fun s => 2 ^ 1 * prev s))
        (span (fun s => if (x s / 2 ^ i).testBit 0 = true then y s else 0))) ≤
      shield 2048 * (1 + span x + span y) := by
    rw [shield_eq]; omega
  exact CostAux.congr (CostAux.le hadd hle) (fun s => by
    have hm := mul_rec (x s / 2 ^ i) (y s)
    simpa [prev] using hm)

private lemma div_rec (a b : ℕ) :
    (let z := (a / 2 / b, a / 2 % b)
     let r := Nat.bit (a.testBit 0) z.2
     let c := decide (0 < b ∧ b ≤ r)
     (Nat.bit c z.1, if c then r - b else r)) = (a / b, a % b) := by
  let q := a / 2 / b
  let r := Nat.bit (a.testBit 0) (a / 2 % b)
  have he : a = r + b * (2 * q) := by
    have h := ALU.recLow a
    have g := Nat.div_add_mod (a / 2) b
    unfold q r
    rw [mul_left_comm]
    simp only [Nat.bit, ALU.low] at h ⊢
    revert h; cases a.testBit 0 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  let c := decide (0 < b ∧ b ≤ r)
  change (Nat.bit c q, if c then r - b else r) = _
  conv => rhs; rw [he]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [q, c]
  rw [Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left]
  have hr : r < 2 * b := by
    have := Nat.mod_lt (a / 2) hb
    unfold r
    cases a.testBit 0 <;> simp [Nat.bit] <;> omega
  rcases lt_or_ge r b with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp [c, h.not_ge, Nat.bit]
  · rw [show r / b = 1 from Nat.div_eq_of_lt_le (k := 1)
      (by simpa using h) (by simpa [mul_comm] using hr),
      Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp [c, h, hb, Nat.bit, add_comm]

lemma bit_le (b : Bool) (x : ℕ) : Nat.bit b x ≤ 2 * x + 1 := by
  cases b <;> simp [Nat.bit]

lemma qrNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => (x s / y s, x s % y s))
      (k + l + span x * (shield 65536 * (1 + span x + span y))) := by
  apply bind₂ hx hy
  rw [← zero_add (span x * _)]
  let D2 := deckAdd (deckAdd D x) y
  have hx2 : Cost D2 x 0 := CostAux.weaken (CostAux.last D x) y
  have hy2 : Cost D2 y 0 := CostAux.last _ y
  refine bitloop x (fun s a => (a / y s, a % y s))
    (by simp only [Nat.zero_div, Nat.zero_mod]; exact CostAux.const D2 (0, 0)) ?_
  intro i
  let zf : σ → ℕ × ℕ := fun s => (x s / 2 ^ i / 2 / y s, x s / 2 ^ i / 2 % y s)
  let D3 := deckAdd D2 zf
  have hz : Cost D3 zf 0 := CostAux.last D2 zf
  have hx3 : Cost D3 x 0 := CostAux.weaken hx2 zf
  have hy3 : Cost D3 y 0 := CostAux.weaken hy2 zf
  have hbit0 : Cost D3 (fun s => (x s / 2 ^ i).testBit 0) 0 :=
    CostAux.map (CostAux.map hx3 (GatesAux.divTwo i)) (GatesAux.testBit 0)
  let rf : σ → ℕ := fun s => Nat.bit ((x s / 2 ^ i).testBit 0) (zf s).2
  have hrf : Cost D3 rf 0 := CostAux.map (CostAux.pair hbit0 (CostAux.snd hz)) GatesAux.bit
  have hpos : Cost D3 (fun s => 0 < y s) (16 * max (span (fun _ : σ => (0 : ℕ))) (span y)) :=
    CostAux.le (ltNat (CostAux.const D3 0) hy3) (by omega)
  have hle_yr : Cost D3 (fun s => y s ≤ rf s) (16 * max (span y) (span rf) + 1) :=
    CostAux.le (leNat hy3 hrf) (by omega)
  let cf : σ → Bool := fun s => decide (0 < y s ∧ y s ≤ rf s)
  have hcf : Cost D3 cf
      ((16 * max (span (fun _ : σ => (0 : ℕ))) (span y)) + (16 * max (span y) (span rf) + 1) + 1) :=
    CostAux.decide_wire _ (CostAux.map (CostAux.pair hpos hle_yr) GatesAux.andProp)
  have hq' : Cost D3 (fun s => Nat.bit (cf s) (zf s).1)
      (((16 * max (span (fun _ : σ => (0 : ℕ))) (span y)) + (16 * max (span y) (span rf) + 1) + 1) + 0 + 0) :=
    CostAux.map (CostAux.pair hcf (CostAux.fst hz)) GatesAux.bit
  have hsub : Cost D3 (fun s => rf s - y s) (16 * max (span rf) (span y)) :=
    CostAux.le (subNat hrf hy3) (by omega)
  have hcfp : Cost D3 (fun s => cf s = true)
      ((16 * max (span (fun _ : σ => (0 : ℕ))) (span y)) + (16 * max (span y) (span rf) + 1) + 1) :=
    CostAux.le (CostAux.map hcf GatesAux.true_eq) (by omega)
  have hr' := iteNat hcfp hsub hrf
  have hpair := CostAux.pair hq' hr'
  have hsp_zero : span (fun _ : σ => (0 : ℕ)) ≤ 1 := span_le_of_lt (b := 1) (fun _ => by decide)
  have hsp_rf : span rf ≤ 1 + span x := by
    apply span_le_of_lt
    intro s
    have hmod : (zf s).2 < 2 ^ span x :=
      (Nat.mod_le _ _).trans_lt ((Nat.div_le_self _ _).trans_lt ((Nat.div_le_self _ _).trans_lt (span_lt x s)))
    have hbl := bit_le ((x s / 2 ^ i).testBit 0) (zf s).2
    dsimp only [rf]
    rw [pow_add, pow_one]; omega
  have hsp_sub : span (fun s => rf s - y s) ≤ 1 + span x := by
    apply span_le_of_lt
    intro s
    exact (Nat.sub_le _ _).trans_lt ((span_lt rf s).trans_le (Nat.pow_le_pow_right (by decide) hsp_rf))
  have hbound :
      (((16 * max (span (fun _ : σ => (0 : ℕ))) (span y)) + (16 * max (span y) (span rf) + 1) + 1) + 0 + 0) +
      (((16 * max (span (fun _ : σ => (0 : ℕ))) (span y)) + (16 * max (span y) (span rf) + 1) + 1) +
        (16 * max (span rf) (span y) + 0) + 4 * max (span (fun s => rf s - y s)) (span rf)) ≤
      shield 65536 * (1 + span x + span y) := by
    rw [shield_eq]; omega
  exact CostAux.congr (CostAux.le hpair hbound) (fun s => by
    have hd := div_rec (x s / 2 ^ i) (y s)
    simpa [zf, rf, cf] using hd)

lemma divNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s / y s)
      (k + l + span x * (shield 65536 * (1 + span x + span y))) :=
  CostAux.fst (qrNat hx hy)

lemma modNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s % y s)
      (k + l + span x * (shield 65536 * (1 + span x + span y))) :=
  CostAux.snd (qrNat hx hy)

lemma sumNat {f : σ → α → ℕ} {ks : α → ℕ}
    (t : Finset α) (h : ∀ i, Cost D (fun s => f s i) (ks i)) :
    Cost D (fun s => t.sum (f s))
      (t.sum ks + t.card * (16 * span (fun s => t.sum (f s)))) := by
  let b := span fun s => t.sum (f s)
  have lt : ∀ s, t.sum (f s) < 2 ^ b := span_lt _
  change Cost _ _ (_ + _ * (16 * b))
  clear_value b
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul, add_zero]
    exact CostAux.const D 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi] at lt ⊢
    have h1 : ∀ s, f s i < 2 ^ b := fun s => by have := lt s; omega
    have h2 : ∀ s, t.sum (f s) < 2 ^ b := fun s => (Nat.le_add_left ..).trans_lt (lt s)
    exact CostAux.le (addN b h1 h2 (h i) (ih h2)) (by
      change ks i + (t.sum ks + t.card * (16 * b)) + 16 * b ≤
        (ks i + t.sum ks) + (insert i t).card * (16 * b)
      rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]; omega)

end Arith
end CostAux

namespace GatesAux

lemma via_fin [Bus α] (f : α → Fin n)
    (h : Gates (fun x => (f x).val) k) : Gates f k :=
  CostAux.fin (fun x => (f x).isLt) h

lemma finAdd :
    Gates (fun p : Fin n × Fin n => p.1 + p.2) (shield 8192 * (1 + Nat.clog 2 n)) := by
  apply via_fin
  simp only [Fin.val_add_eq_ite]
  let D0 := Deck.own (Fin n × Fin n)
  have ha : Cost D0 (fun p : Fin n × Fin n => p.1.val) 0 :=
    CostAux.fin_val (CostAux.fst (CostAux.own _))
  have hb : Cost D0 (fun p : Fin n × Fin n => p.2.val) 0 :=
    CostAux.fin_val (CostAux.snd (CostAux.own _))
  have hsum := CostAux.addNat ha hb
  have hle := CostAux.leNat (CostAux.const D0 n) hsum
  have hsub := CostAux.subNat hsum (CostAux.const D0 n)
  have hite := CostAux.iteNat hle hsub hsum
  have hspa : span (fun p : Fin n × Fin n => p.1.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => p.1.isLt.trans_le (Nat.le_pow_clog (by decide) n))
  have hspb : span (fun p : Fin n × Fin n => p.2.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => p.2.isLt.trans_le (Nat.le_pow_clog (by decide) n))
  have hspn : span (fun _ : Fin n × Fin n => n) ≤ 1 + Nat.clog 2 n :=
    span_le_of_lt (fun _ => by
      have h1 := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [pow_add, pow_one]; have := pow_pos (by decide : 0 < 2) (Nat.clog 2 n); omega)
  have hsps : span (fun p : Fin n × Fin n => p.1.val + p.2.val) ≤ 1 + Nat.clog 2 n :=
    span_le_of_lt (fun p => by
      have h1 := p.1.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)
      have h2 := p.2.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)
      rw [pow_add, pow_one]; omega)
  have hspsub : span (fun p : Fin n × Fin n => p.1.val + p.2.val - n) ≤ 1 + Nat.clog 2 n :=
    span_le_of_lt (fun p => (Nat.sub_le _ _).trans_lt
      ((span_lt (fun p : Fin n × Fin n => p.1.val + p.2.val) p).trans_le
        (Nat.pow_le_pow_right (by decide) hsps)))
  exact CostAux.le hite (by rw [shield_eq]; omega)

private lemma sub_val (a b : Fin n) :
    (a - b).val = if a.val < b.val then n - b.val + a.val else a.val - b.val := by
  split
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
  · exact Fin.sub_val_of_le (by omega)

lemma finSub :
    Gates (fun p : Fin n × Fin n => p.1 - p.2) (shield 8192 * (1 + Nat.clog 2 n)) := by
  apply via_fin
  simp only [sub_val]
  let D0 := Deck.own (Fin n × Fin n)
  have ha : Cost D0 (fun p : Fin n × Fin n => p.1.val) 0 :=
    CostAux.fin_val (CostAux.fst (CostAux.own _))
  have hb : Cost D0 (fun p : Fin n × Fin n => p.2.val) 0 :=
    CostAux.fin_val (CostAux.snd (CostAux.own _))
  have hlt := CostAux.ltNat ha hb
  have hnb := CostAux.subNat (CostAux.const D0 n) hb
  have hnba := CostAux.addNat hnb ha
  have hab := CostAux.subNat ha hb
  have hite := CostAux.iteNat hlt hnba hab
  have hspa : span (fun p : Fin n × Fin n => p.1.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => p.1.isLt.trans_le (Nat.le_pow_clog (by decide) n))
  have hspb : span (fun p : Fin n × Fin n => p.2.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => p.2.isLt.trans_le (Nat.le_pow_clog (by decide) n))
  have hspn : span (fun _ : Fin n × Fin n => n) ≤ 1 + Nat.clog 2 n :=
    span_le_of_lt (fun _ => by
      have h1 := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [pow_add, pow_one]; have := pow_pos (by decide : 0 < 2) (Nat.clog 2 n); omega)
  have hspnb : span (fun p : Fin n × Fin n => n - p.2.val) ≤ 1 + Nat.clog 2 n :=
    span_le_of_lt (fun p => (Nat.sub_le _ _).trans_lt
      (by have h1 := Nat.le_pow_clog (by decide : 1 < 2) n; rw [pow_add, pow_one]; have := pow_pos (by decide : 0 < 2) (Nat.clog 2 n); omega))
  have hspnba : span (fun p : Fin n × Fin n => n - p.2.val + p.1.val) ≤ 1 + Nat.clog 2 n :=
    span_le_of_lt (fun p => by
      have h1 := Nat.le_pow_clog (by decide : 1 < 2) n
      have h2 := p.1.isLt
      rw [pow_add, pow_one]; omega)
  have hspab : span (fun p : Fin n × Fin n => p.1.val - p.2.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => (Nat.sub_le _ _).trans_lt (p.1.isLt.trans_le (Nat.le_pow_clog (by decide) n)))
  exact CostAux.le hite (by rw [shield_eq]; omega)

lemma fin_lt :
    Gates (fun p : Fin n × Fin n => p.1 < p.2) (128 * (1 + Nat.clog 2 n)) := by
  change Gates (fun p : Fin n × Fin n => p.1.val < p.2.val) _
  let D0 := Deck.own (Fin n × Fin n)
  have ha : Cost D0 (fun p : Fin n × Fin n => p.1.val) 0 :=
    CostAux.fin_val (CostAux.fst (CostAux.own _))
  have hb : Cost D0 (fun p : Fin n × Fin n => p.2.val) 0 :=
    CostAux.fin_val (CostAux.snd (CostAux.own _))
  have hspa : span (fun p : Fin n × Fin n => p.1.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => p.1.isLt.trans_le (Nat.le_pow_clog (by decide) n))
  have hspb : span (fun p : Fin n × Fin n => p.2.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => p.2.isLt.trans_le (Nat.le_pow_clog (by decide) n))
  exact CostAux.le (CostAux.ltNat ha hb) (by omega)

lemma fin_le :
    Gates (fun p : Fin n × Fin n => p.1 ≤ p.2) (128 * (1 + Nat.clog 2 n)) := by
  change Gates (fun p : Fin n × Fin n => p.1.val ≤ p.2.val) _
  let D0 := Deck.own (Fin n × Fin n)
  have ha : Cost D0 (fun p : Fin n × Fin n => p.1.val) 0 :=
    CostAux.fin_val (CostAux.fst (CostAux.own _))
  have hb : Cost D0 (fun p : Fin n × Fin n => p.2.val) 0 :=
    CostAux.fin_val (CostAux.snd (CostAux.own _))
  have hspa : span (fun p : Fin n × Fin n => p.1.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => p.1.isLt.trans_le (Nat.le_pow_clog (by decide) n))
  have hspb : span (fun p : Fin n × Fin n => p.2.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun p => p.2.isLt.trans_le (Nat.le_pow_clog (by decide) n))
  exact CostAux.le (CostAux.leNat ha hb) (by omega)

lemma finSucc :
    Gates (@Fin.succ n) (128 * (1 + Nat.clog 2 n)) := by
  apply via_fin
  change Gates (fun i : Fin n => i.val + 1) _
  let D0 := Deck.own (Fin n)
  have hi : Cost D0 (fun i : Fin n => i.val) 0 := CostAux.fin_val (CostAux.own _)
  have hspi : span (fun i : Fin n => i.val) ≤ Nat.clog 2 n :=
    span_le_of_lt (fun i => i.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n))
  have h1 := CostAux.succNat hi
  exact CostAux.le h1 (by omega)

end GatesAux

instance readySigned (m : ℕ) : Ready (Signed m) :=
  ReadyAux.equiv (Signed.equiv m)

lemma SignedAux.card (m : ℕ) : Nat.card (Signed m) = 2 * m + 1 := by
  rw [Nat.card_congr (Signed.equiv m), Nat.card_fin]

lemma SignedAux.width_eq (m : ℕ) : width (Signed m) = Nat.clog 2 (2 * m + 1) :=
  width_fin

end Conjectures.Bsd.FlatsIndstepDeployApiV1
