import Mathlib
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M03WireBus

/-!
`Nat` / `Fin` / `Bits` / `Signed` circuit cost rules for `FlatsIndstepDeployApiV1`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`OAI/NumberTheory/HeckeWeil/Flats/Wire/{Nat,Arith,Int}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.FlatsIndstepDeployApiV1

open Conjectures.Bsd.ShaFlatsIndstepV1

instance busNat : Bus ℕ where
  Pin := ℕ
  send := Nat.testBit
  inj _ _ h := Nat.eq_of_testBit_eq (congrFun h)

variable {σ : Type} {D : Deck σ} {n k l : ℕ}

def peak (x : σ → ℕ) : ℕ := sSup (Set.range x)

lemma le_peak [Finite σ] (x : σ → ℕ) (s : σ) : x s ≤ peak x :=
  le_csSup (Set.finite_range x).bddAbove ⟨s, rfl⟩

lemma peak_le (x : σ → ℕ) {m : ℕ} (h : ∀ s, x s ≤ m) : peak x ≤ m := by
  unfold peak
  rcases Set.eq_empty_or_nonempty (Set.range x) with he | hne
  · rw [he, csSup_empty]; exact Nat.zero_le m
  · exact csSup_le hne (by rintro _ ⟨s, rfl⟩; exact h s)

lemma GatesAux.testBit (i : ℕ) :
    Gates (fun x : ℕ => x.testBit i) 0 :=
  CostAux.zero_bool.mpr (.inl ⟨i, rfl⟩)

lemma high_fin (x : Fin n) (i : ℕ) (h : Nat.clog 2 n ≤ i) :
    x.val.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  calc x.val < n := x.isLt
    _ ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h

lemma ext_low_fin (x y : Fin n) (b : ℕ) (hb : Nat.clog 2 n ≤ b)
    (h : ∀ i : Fin b, x.val.testBit i = y.val.testBit i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i b with hl | hg
  · exact h ⟨i, hl⟩
  · rw [high_fin x i (hb.trans hg), high_fin y i (hb.trans hg)]

lemma width_fin : width (Fin n) = Nat.clog 2 n :=
  Nat.card_fin _

lemma CostAux.fin {x : σ → ℕ} (hf : ∀ s, x s < n) (h : Cost D x k) :
    Cost D (fun s => (⟨x s, hf s⟩ : Fin n)) k :=
  MakesAux.restrict h (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.val i, rfl⟩)

lemma GatesAux.fin_val : Gates (@Fin.val n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  rcases lt_or_ge i (Nat.clog 2 n) with hl | hg
  · exact .inl ⟨⟨i, hl⟩, rfl⟩
  · exact .inr ⟨false, funext (fun x => (high_fin x i hg).symm)⟩

lemma CostAux.fin_val {x : σ → Fin n} (h : Cost D x k) :
    Cost D (fun s => (x s).val) k :=
  CostAux.le (CostAux.map h GatesAux.fin_val) (by omega)

def span (x : σ → ℕ) : ℕ := Nat.clog 2 (peak x + 1)

lemma span_lt [Finite σ] (x : σ → ℕ) (s : σ) : x s < 2 ^ span x := by
  have h1 : x s + 1 ≤ peak x + 1 := Nat.add_le_add_right (le_peak x s) 1
  have h2 : peak x + 1 ≤ 2 ^ span x := Nat.le_pow_clog (by decide) (peak x + 1)
  omega

lemma span_le_of_lt [Finite σ] {x : σ → ℕ} {b : ℕ} (h : ∀ s, x s < 2 ^ b) : span x ≤ b := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  have hp : peak x ≤ 2 ^ b - 1 := peak_le x (fun s => by have := h s; omega)
  have hpos : 0 < 2 ^ b := pow_pos (by decide) b
  omega

lemma GatesAux.bit : Gates (fun p : Bool × ℕ => Nat.bit p.1 p.2) 0 := by
  apply Makes.free
  rintro _ ⟨_ | i, rfl⟩
  · exact .inl ⟨Sum.inl (), funext (fun _ => (Nat.testBit_bit_zero ..).symm)⟩
  · exact .inl ⟨Sum.inr i, funext (fun _ => (Nat.testBit_bit_succ ..).symm)⟩

lemma GatesAux.modTwo (n : ℕ) :
    Gates (fun x : ℕ => x % 2 ^ n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  change (fun x => (x % 2 ^ n).testBit i) ∈ _
  by_cases h : i < n
  · simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]
    exact .inl ⟨i, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_mod_two_pow, h])⟩

lemma GatesAux.divTwo (n : ℕ) :
    Gates (fun x : ℕ => x / 2 ^ n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  exact .inl ⟨i + n, funext (fun _ => (Nat.testBit_div_two_pow ..).symm)⟩

lemma GatesAux.twoMul (n : ℕ) :
    Gates (fun x : ℕ => 2 ^ n * x) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  change (fun x => (2 ^ n * x).testBit i) ∈ _
  by_cases h : i ≥ n
  · simp only [Nat.testBit_two_pow_mul, h, decide_true, Bool.true_and]
    exact .inl ⟨i - n, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_two_pow_mul, h])⟩

lemma GatesAux.mulTwo (n : ℕ) :
    Gates (fun x : ℕ => x * 2 ^ n) 0 :=
  gates_congr (GatesAux.twoMul n) (fun _ => mul_comm ..)

lemma GatesAux.half : Gates (fun x : ℕ => x / 2) 0 :=
  GatesAux.divTwo 1

lemma GatesAux.boolNat : Gates Bool.toNat 0 := by
  have h : Gates (fun b : Bool => Nat.bit b 0) 0 :=
    CostAux.map (CostAux.pair (CostAux.own Bool) (CostAux.const (.own Bool) (0 : ℕ))) GatesAux.bit
  exact gates_congr h (by decide)

namespace ALU

def low (x : ℕ) := x.testBit 0

def maj (a b c : Bool) := a && b || (a || b) && c

def add (x y : ℕ) (b : Bool) : ℕ := x + y + b.toNat

def sub (x y : ℕ) (b : Bool) : Bool × ℕ :=
  (decide (x < y + b.toNat), x - (y + b.toNat))

lemma recLow (x : ℕ) : x = Nat.bit (low x) (x / 2) := by
  simp [low, Nat.bit]
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

lemma add_rec (x y : ℕ) (b : Bool) :
    Nat.bit (xor b (xor (low x) (low y)))
      (add (x / 2) (y / 2) (maj (low x) (low y) b)) = add x y b := by
  conv => rhs; rw [recLow x, recLow y]
  generalize x / 2 = a; generalize y / 2 = c
  cases low x <;> cases low y <;> cases b <;>
    simp [Nat.bit, add, maj] <;> omega

lemma sub_rec (x y : ℕ) (b : Bool) :
    (let z := sub (x / 2) (y / 2) (maj (!low x) (low y) b)
     (z.1, Nat.bit (xor b (xor (low x) (low y)) && !z.1) z.2)) = sub x y b := by
  conv => rhs; rw [recLow x, recLow y]
  generalize x / 2 = a; generalize y / 2 = c
  cases low x <;> cases low y <;> cases b <;>
    simp [Nat.bit, sub, maj, Bool.cond_eq_ite] <;> try split
  all_goals omega

lemma maj_cost {a b c : σ → Bool} (ha : Cost D a 0) (hb : Cost D b 0) (hc : Cost D c 0) :
    Cost D (fun s => maj (a s) (b s) (c s)) 8 := by
  have hab : Cost D (fun s => a s && b s) 1 :=
    CostAux.map (CostAux.pair ha hb) GatesAux.andBool
  have hor : Cost D (fun s => a s || b s) 1 :=
    CostAux.map (CostAux.pair ha hb) GatesAux.orBool
  have hrc : Cost D (fun s => (a s || b s) && c s) 2 :=
    CostAux.map (CostAux.pair hor hc) GatesAux.andBool
  exact CostAux.le (CostAux.map (CostAux.pair hab hrc) GatesAux.orBool) (by omega)

lemma add_cost (n) {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => add (x s) (y s) (b s)) (16 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    have h : Cost D (fun s => (b s).toNat) 0 := CostAux.map hb GatesAux.boolNat
    exact CostAux.congr h (by intro s; rw [fx, fy]; cases b s <;> rfl)
  | succ n ih =>
    have hxl : Cost D (fun s => low (x s)) 0 := CostAux.map hx (GatesAux.testBit 0)
    have hyl : Cost D (fun s => low (y s)) 0 := CostAux.map hy (GatesAux.testBit 0)
    let mf : σ → Bool := fun s => maj (low (x s)) (low (y s)) (b s)
    have hc : Cost D mf 8 := maj_cost hxl hyl hb
    rw [show 16 * (n + 1) = 8 + (16 * n + 8) by omega]
    apply CostAux.bind hc
    have hr := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      (CostAux.weaken (CostAux.map hx GatesAux.half) mf)
      (CostAux.weaken (CostAux.map hy GatesAux.half) mf)
      (CostAux.last D mf)
    have hxl' := CostAux.weaken hxl mf
    have hyl' := CostAux.weaken hyl mf
    have hb' := CostAux.weaken hb mf
    have hx1 : Cost (deckAdd D mf) (fun s => xor (low (x s)) (low (y s))) 1 :=
      CostAux.map (CostAux.pair hxl' hyl') GatesAux.xorBool
    have hx2 : Cost (deckAdd D mf) (fun s => xor (b s) (xor (low (x s)) (low (y s)))) 2 := by
      have h := CostAux.map (CostAux.pair hb' hx1) GatesAux.xorBool
      exact CostAux.le h (by omega)
    have hbit := CostAux.map (CostAux.pair hx2 hr) GatesAux.bit
    exact CostAux.congr (CostAux.le hbit (by omega)) (fun s => add_rec ..)

lemma sub_cost (n) {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => sub (x s) (y s) (b s)) (16 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    have h : Cost D (fun s => (b s, (0 : ℕ))) 0 :=
      CostAux.pair hb (CostAux.const D (0 : ℕ))
    exact CostAux.congr h (by intro s; rw [fx, fy]; cases b s <;> rfl)
  | succ n ih =>
    have hxl : Cost D (fun s => low (x s)) 0 := CostAux.map hx (GatesAux.testBit 0)
    have hyl : Cost D (fun s => low (y s)) 0 := CostAux.map hy (GatesAux.testBit 0)
    have hnx : Cost D (fun s => !low (x s)) 1 := CostAux.map hxl GatesAux.notBool
    let mf : σ → Bool := fun s => maj (!low (x s)) (low (y s)) (b s)
    have hc : Cost D mf 8 := by
      have hab : Cost D (fun s => !low (x s) && low (y s)) 2 := by
        have h := CostAux.map (CostAux.pair hnx hyl) GatesAux.andBool
        exact CostAux.le h (by omega)
      have hor : Cost D (fun s => !low (x s) || low (y s)) 2 := by
        have h := CostAux.map (CostAux.pair hnx hyl) GatesAux.orBool
        exact CostAux.le h (by omega)
      have hrc : Cost D (fun s => (!low (x s) || low (y s)) && b s) 3 := by
        have h := CostAux.map (CostAux.pair hor hb) GatesAux.andBool
        exact CostAux.le h (by omega)
      have h := CostAux.map (CostAux.pair hab hrc) GatesAux.orBool
      exact CostAux.le h (by omega)
    rw [show 16 * (n + 1) = 8 + (16 * n + 8) by omega]
    apply CostAux.bind hc
    let rf : σ → Bool × ℕ := fun s => sub (x s / 2) (y s / 2) (mf s)
    have hr : Cost (deckAdd D mf) rf (16 * n) := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      (CostAux.weaken (CostAux.map hx GatesAux.half) mf)
      (CostAux.weaken (CostAux.map hy GatesAux.half) mf)
      (CostAux.last D mf)
    have hxl' := CostAux.weaken hxl mf
    have hyl' := CostAux.weaken hyl mf
    have hb' := CostAux.weaken hb mf
    have hstep : Cost (deckAdd (deckAdd D mf) rf) (fun s => sub (x s) (y s) (b s)) 8 := by
      let D2 := deckAdd (deckAdd D mf) rf
      have hz : Cost D2 rf 0 := CostAux.last (deckAdd D mf) rf
      have hx1 : Cost D2 (fun s => xor (low (x s)) (low (y s))) 1 :=
        CostAux.map (CostAux.pair (CostAux.weaken hxl' rf) (CostAux.weaken hyl' rf)) GatesAux.xorBool
      have hx2 : Cost D2 (fun s => xor (b s) (xor (low (x s)) (low (y s)))) 2 := by
        have h := CostAux.map (CostAux.pair (CostAux.weaken hb' rf) hx1) GatesAux.xorBool
        exact CostAux.le h (by omega)
      have hnz : Cost D2 (fun s => !(rf s).1) 1 :=
        CostAux.map (CostAux.fst hz) GatesAux.notBool
      have hand : Cost D2
          (fun s => xor (b s) (xor (low (x s)) (low (y s))) && !(rf s).1) 4 := by
        have h := CostAux.map (CostAux.pair hx2 hnz) GatesAux.andBool
        exact CostAux.le h (by omega)
      have hbit : Cost D2
          (fun s => Nat.bit (xor (b s) (xor (low (x s)) (low (y s))) && !(rf s).1) (rf s).2) 4 := by
        have h := CostAux.map (CostAux.pair hand (CostAux.snd hz)) GatesAux.bit
        exact CostAux.le h (by omega)
      have hpair : Cost D2
          (fun s => ((rf s).1,
            Nat.bit (xor (b s) (xor (low (x s)) (low (y s))) && !(rf s).1) (rf s).2)) 8 := by
        have h := CostAux.pair (CostAux.fst hz) hbit
        exact CostAux.le h (by omega)
      exact CostAux.congr hpair (fun s => sub_rec ..)
    exact CostAux.bind hr hstep

end ALU

namespace CostAux

variable {x y : σ → ℕ}

lemma addN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * n) := by
  apply CostAux.bind (CostAux.pair hx hy)
  have h := CostAux.last D (fun s => (x s, y s))
  have g := ALU.add_cost n fx fy (CostAux.fst h) (CostAux.snd h) (CostAux.const _ false)
  simpa [ALU.add] using g

lemma addNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * max (span x) (span y)) :=
  addN _
    (fun s => (span_lt x s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (fun s => (span_lt y s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    hx hy

lemma ltN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 16 * n) := by
  apply CostAux.bind (CostAux.pair hx hy)
  have h := CostAux.last D (fun s => (x s, y s))
  have g := CostAux.fst (ALU.sub_cost n fx fy (CostAux.fst h) (CostAux.snd h) (CostAux.const _ false))
  exact CostAux.congr (CostAux.map g GatesAux.true_eq) (by simp [ALU.sub])

lemma ltNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 16 * max (span x) (span y)) :=
  ltN _
    (fun s => (span_lt x s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (fun s => (span_lt y s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    hx hy

lemma subN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 16 * n) := by
  apply CostAux.bind (CostAux.pair hx hy)
  have h := CostAux.last D (fun s => (x s, y s))
  have g := CostAux.snd (ALU.sub_cost n fx fy (CostAux.fst h) (CostAux.snd h) (CostAux.const _ false))
  simpa [ALU.sub] using g

lemma subNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 16 * max (span x) (span y)) :=
  subN _
    (fun s => (span_lt x s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (fun s => (span_lt y s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    hx hy

lemma bind₂ {α β γ : Type} [Bus α] [Bus β] [Bus γ] {a : σ → α} {b : σ → β}
    {c : σ → γ} (ha : Cost D a k) (hb : Cost D b l)
    (hc : Cost (deckAdd (deckAdd D a) b) c n) : Cost D c (k + l + n) := by
  rw [add_assoc]; exact CostAux.bind ha (CostAux.bind (CostAux.weaken hb _) hc)

section
variable {m : ℕ} {p : σ → Prop} [∀ s, Decidable (p s)]

lemma iteN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * n) := by
  have h := CostAux.fin_val (CostAux.itePin hp (CostAux.fin fx hx) (CostAux.fin fy hy))
  rw [width_fin, Nat.clog_pow 2 n (by decide)] at h
  exact CostAux.congr h (by intro s; split <;> rfl)

lemma iteNat [Finite σ] (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * max (span x) (span y)) :=
  iteN _
    (fun s => (span_lt x s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    (fun s => (span_lt y s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    hp hx hy

lemma diteNat [Finite σ]
    (a : (s : σ) → p s → ℕ) (b : (s : σ) → ¬p s → ℕ)
    (hp : Cost D p k)
    (ha : Cost (deckPull D Subtype.val) (fun t : {s // p s} => a t.1 t.2) l)
    (hb : Cost (deckPull D Subtype.val) (fun t : {s // ¬p s} => b t.1 t.2) m) :
    Cost D (fun s => dite (p s) (a s) (b s))
      (k + (l + m) + 4 * max (span (fun t : {s // p s} => a t.1 t.2))
        (span (fun t : {s // ¬p s} => b t.1 t.2))) := by
  let f := fun t : {s // p s} => a t.1 t.2
  let g := fun t : {s // ¬p s} => b t.1 t.2
  let n := max (span f) (span g)
  have hf : ∀ t, f t < 2 ^ n :=
    fun t => (span_lt f t).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hg : ∀ t, g t < 2 ^ n :=
    fun t => (span_lt g t).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h := CostAux.fin_val (CostAux.ditePin
    (fun s e => (⟨a s e, hf ⟨s, e⟩⟩ : Fin (2 ^ n)))
    (fun s e => (⟨b s e, hg ⟨s, e⟩⟩ : Fin (2 ^ n))) hp
    (CostAux.fin hf ha) (CostAux.fin hg hb))
  rw [width_fin, Nat.clog_pow 2 n (by decide)] at h
  exact CostAux.congr h (by intro s; split <;> rfl)

end

variable [Finite σ]

lemma leNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s ≤ y s) (k + l + (16 * max (span x) (span y) + 1)) := by
  apply bind₂ hx hy
  have hx' : Cost (deckAdd (deckAdd D x) y) x 0 := CostAux.weaken (CostAux.last D x) y
  have hy' : Cost (deckAdd (deckAdd D x) y) y 0 := CostAux.last _ y
  have h1 := CostAux.map (ltNat hy' hx') GatesAux.notProp
  have hle : 0 + 0 + 16 * max (span y) (span x) + 1 ≤ 16 * max (span x) (span y) + 1 := by
    rw [max_comm]; omega
  exact CostAux.congr (CostAux.le h1 hle) (by simp)

lemma eqNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s = y s) (k + l + 64 * (1 + max (span x) (span y))) := by
  apply bind₂ hx hy
  have hx' : Cost (deckAdd (deckAdd D x) y) x 0 := CostAux.weaken (CostAux.last D x) y
  have hy' : Cost (deckAdd (deckAdd D x) y) y 0 := CostAux.last _ y
  have h1 := CostAux.map (CostAux.pair (leNat hx' hy') (leNat hy' hx')) GatesAux.andProp
  have hle : (0 + 0 + (16 * max (span x) (span y) + 1)) +
      (0 + 0 + (16 * max (span y) (span x) + 1)) + 1 ≤
      64 * (1 + max (span x) (span y)) := by
    rw [max_comm (span y) (span x)]; omega
  exact CostAux.congr (CostAux.le h1 hle) (fun _ => by simp only [le_antisymm_iff])

lemma minNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => min (x s) (y s)) (k + l + 32 * max (span x) (span y)) := by
  apply bind₂ hx hy
  have hx' : Cost (deckAdd (deckAdd D x) y) x 0 := CostAux.weaken (CostAux.last D x) y
  have hy' : Cost (deckAdd (deckAdd D x) y) y 0 := CostAux.last _ y
  have h1 := iteNat (ltNat hx' hy') hx' hy'
  exact CostAux.congr (CostAux.le h1 (by omega)) (by intro; split <;> omega)

lemma maxNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => max (x s) (y s)) (k + l + 32 * max (span x) (span y)) := by
  apply bind₂ hx hy
  have hx' : Cost (deckAdd (deckAdd D x) y) x 0 := CostAux.weaken (CostAux.last D x) y
  have hy' : Cost (deckAdd (deckAdd D x) y) y 0 := CostAux.last _ y
  have h1 := iteNat (ltNat hx' hy') hy' hx'
  have hle : (0 + 0 + 16 * max (span x) (span y)) + (0 + 0) + 4 * max (span y) (span x) ≤
      32 * max (span x) (span y) := by
    rw [max_comm (span y) (span x)]; omega
  exact CostAux.congr (CostAux.le h1 hle) (by intro; split <;> omega)

lemma succNat (hx : Cost D x k) :
    Cost D (fun s => Nat.succ (x s)) (k + 16 * max (span x) 1) := by
  have h1 : ∀ s : σ, (1 : ℕ) < 2 ^ max (span x) 1 := fun _ =>
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h := addN (max (span x) 1)
    (fun s => (span_lt x s).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    h1 hx (CostAux.const D 1)
  simpa using h

end CostAux

def bits (n : ℕ) (x : ℕ) : Bits n := fun i => x.testBit i

lemma card_bits : Nat.card (Bits n) = 2 ^ n := by
  unfold Bits; rw [Nat.card_fun, Nat.card_fin]; simp

def bitsEquiv (n : ℕ) : Fin (2 ^ n) ≃ Bits n :=
  Equiv.ofBijective (fun x => bits n x.val) (by
    have hc : Nat.card (Fin (2 ^ n)) = Nat.card (Bits n) := by rw [Nat.card_fin, card_bits]
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, hc⟩
    intro x y h
    exact ext_low_fin x y n (by rw [Nat.clog_pow 2 n (by decide)]) (congrFun h))

def ofBits (b : Bits n) : ℕ := ((bitsEquiv n).symm b).val

lemma ofBits_lt (b : Bits n) : ofBits b < 2 ^ n :=
  ((bitsEquiv n).symm b).isLt

@[simp] lemma bits_ofBits (b : Bits n) : bits n (ofBits b) = b :=
  (bitsEquiv n).apply_symm_apply b

lemma ofBits_bits (x : ℕ) (h : x < 2 ^ n) : ofBits (bits n x) = x :=
  congrArg Fin.val ((bitsEquiv n).symm_apply_apply ⟨x, h⟩)

lemma ofBits_bits_mod (x n : ℕ) : ofBits (bits n x) = x % 2 ^ n := by
  have h : bits n x = bits n (x % 2 ^ n) := by
    funext i; simp [bits, Nat.testBit_mod_two_pow]
  rw [h, ofBits_bits _ (Nat.mod_lt _ (by positivity))]

lemma GatesAux.toBits : Gates (bits n) 0 :=
  MakesAux.sub (by rintro _ ⟨⟨i, _⟩, rfl⟩; exact ⟨i.val, rfl⟩)

lemma GatesAux.fromBits : Gates (@ofBits n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  rcases lt_or_ge i n with hl | hg
  · let j : Fin n := ⟨i, hl⟩
    exact .inl ⟨⟨j, ()⟩, funext (fun b => (congrFun (bits_ofBits b) j).symm)⟩
  · exact .inr ⟨false, funext (fun b =>
      (Nat.testBit_lt_two_pow ((ofBits_lt b).trans_le (Nat.pow_le_pow_right (by decide) hg))).symm)⟩

instance readyFin : Ready (Fin n) := by
  by_cases he : Nat.clog 2 n = 0
  · have : IsEmpty (Bus.Pin (Fin n)) := by
      change IsEmpty (Fin (Nat.clog 2 n))
      rw [he]
      infer_instance
    exact ReadyAux.empty
  have hn : n ≠ 0 := by rintro rfl; exact he (by simp)
  apply ReadyAux.of_test
  rw [width_fin]
  have hp : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hv (u : Bits (Nat.clog 2 n)) :
      (¬ n - 1 < ofBits u) ↔ Valid (Fin n) u := by
    constructor
    · exact fun h => ⟨⟨ofBits u, by omega⟩, bits_ofBits u⟩
    · rintro ⟨i, rfl⟩
      change ¬ _ < ofBits (bits _ i.val)
      rw [ofBits_bits _ (i.isLt.trans_le hp)]
      omega
  have c : Cost (.own (Bits (Nat.clog 2 n))) (fun u => n - 1 < ofBits u)
      (16 * Nat.clog 2 n) := by
    simpa using CostAux.ltN (Nat.clog 2 n) (x := fun _ => n - 1)
      (fun _ => by omega) ofBits_lt (CostAux.const _ _) GatesAux.fromBits
  exact CostAux.le (CostAux.congr (CostAux.map c GatesAux.notProp) (fun u => propext (hv u)))
    (by omega)

end Conjectures.Bsd.FlatsIndstepDeployApiV1
