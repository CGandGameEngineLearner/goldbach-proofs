import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U80
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.FlintInit
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports and entry declaration from quietsmile, c4e02a3780c8e4384a96b6199cc57c929628b6f9.

/- FlintDigits -/
section
namespace Linnik2.Flint
open Finset
noncomputable section

abbrev Point := ℕ → ℝ
def Free (x : Point) := ∀ i, |x i| ≤ 1

def digit : ℕ → ℕ → ℕ
  | 0,k => k % 16
  | i+1,k => digit i (k / 16)

def Fits (k d : ℕ) := ∀ i, digit i k ≤ d

def mon (x : Point) (k : ℕ) : ℝ :=
  ∏ i ∈ range 64, x i ^ digit i k

variable {k l d e : ℕ} {x : Point}

lemma digit_zero (i : ℕ) : digit i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simpa only [digit,Nat.zero_div] using ih

lemma digit_power (i j : ℕ) : digit i (16^j) = if i = j then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [digit,pow_succ]
  | succ i ih =>
    cases j with
    | zero =>
      change digit i 0 = _
      simp [digit_zero]
    | succ j =>
      rw [digit,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 16),ih]
      simp

lemma Fits.mono (h : Fits k d) (hle : d ≤ e) : Fits k e :=
  fun i => (h i).trans hle

lemma Fits.tail (h : Fits k d) : Fits (k/16) d :=
  fun i => h (i+1)

lemma Fits.add_digit (hk : Fits k d) (hl : Fits l e) (hs : d+e ≤ 15) (i : ℕ) :
    digit i (k+l) = digit i k + digit i l := by
  induction i generalizing k l with
  | zero =>
    have h₁ : k % 16 + l % 16 ≤ d+e := Nat.add_le_add (hk 0) (hl 0)
    rw [digit,digit,digit,Nat.add_mod,Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    have h₁ : k % 16 + l % 16 ≤ d+e := Nat.add_le_add (hk 0) (hl 0)
    have h₂ : (k+l)/16 = k/16 + l/16 := by omega
    rw [digit,digit,digit,h₂,ih hk.tail hl.tail]

lemma Fits.sum (hk : Fits k d) (hl : Fits l e) (hs : d+e ≤ 15) :
    Fits (k+l) (d+e) := by
  intro i
  rw [hk.add_digit hl hs]
  exact Nat.add_le_add (hk i) (hl i)

lemma mon_zero (x : Point) : mon x 0 = 1 := by simp [mon,digit_zero]

lemma mon_atom (h : k < 64) : mon x (16^k) = x k := by
  rw [mon,prod_eq_single k]
  · simp [digit_power]
  · intro i _ hi
    simp [digit_power,hi]
  · exact fun hn => False.elim (hn (mem_range.mpr h))

lemma mon_add (hk : Fits k d) (hl : Fits l e) (hs : d+e ≤ 15) :
    mon x (k+l) = mon x k * mon x l := by
  simp only [mon,hk.add_digit hl hs,pow_add,prod_mul_distrib]

lemma mon_bound (h : Free x) (k : ℕ) : |mon x k| ≤ 1 := by
  rw [mon,Finset.abs_prod]
  refine (prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
  intro i _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (h i)

end
end Linnik2.Flint
end

/- FlintRows -/
section
namespace Linnik2.Flint.Rows
noncomputable section

def val (x : Point) : Rows → ℝ
  | nil => 0
  | term k p n t => ((p:ℝ)-n)*mon x k + val x t

def ok (d : ℕ) : Rows → Prop
  | nil => True
  | term k _ _ t => Fits k d ∧ ok d t

variable {d e : ℕ} {a b : Rows} {x : Point}

lemma ok.mono (ha : ok d a) (h : d ≤ e) : ok e a := by
  induction a with
  | nil => trivial
  | term i p n t ih =>
    rw [ok] at *
    exact ⟨ha.1.mono h,ih ha.2⟩

lemma join_ok (ha : ok d a) (hb : ok d b) :
    ok d (join a b) ∧ val x (join a b) = val x a + val x b := by
  induction a with
  | nil => exact ⟨hb,(zero_add _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨h₁,h₂⟩ := ih ha.2
    change ok d (term i p n (join t b)) ∧ val x (term i p n (join t b)) = _
    exact ⟨⟨ha.1,h₁⟩,by rw [val,h₂,val,add_assoc]⟩

lemma step_ok {f : Rows → Rows → Rows}
    (ih : ∀ a b, ok d a → ok d b → ok d (f a b) ∧ val x (f a b) = val x a + val x b)
    (ha : ok d a) (hb : ok d b) :
    ok d (step f a b) ∧ val x (step f a b) = val x a + val x b := by
  cases a with
  | nil => exact ⟨hb,(zero_add _).symm⟩
  | term i p n t =>
    cases b with
    | nil => exact ⟨ha,(add_zero _).symm⟩
    | term j q m u =>
      rw [ok] at ha hb
      by_cases hij : i ≤ j
      · have he : Nat.ble i j = true := Nat.ble_eq.mpr hij
        by_cases hij' : i = j
        · subst j
          obtain ⟨h₁,h₂⟩ := ih t u ha.2 hb.2
          simp only [step,he,Nat.beq_refl,ok,val,h₂]
          have ca (r s : ℕ) : ((Nat.add r s:ℕ):ℝ) = r+s := Nat.cast_add _ _
          exact ⟨⟨ha.1,h₁⟩,by rw [ca,ca];ring⟩
        have hn : Nat.beq i j = false := by
          cases e : Nat.beq i j with
          | false => rfl
          | true => exact False.elim (hij' (Nat.eq_of_beq_eq_true e))
        obtain ⟨h₁,h₂⟩ := ih t (term j q m u) ha.2 hb
        simp only [step,he,hn,ok,val,h₂]
        exact ⟨⟨ha.1,h₁⟩,by ring⟩
      have he : Nat.ble i j = false := by
        cases e : Nat.ble i j with
        | false => rfl
        | true => exact False.elim (hij (Nat.ble_eq.mp e))
      obtain ⟨h₁,h₂⟩ := ih (term i p n t) u ha hb.2
      simp only [step,he,ok,val,h₂]
      exact ⟨⟨hb.1,h₁⟩,by ring⟩

lemma merge_ok (k : ℕ) (ha : ok d a) (hb : ok d b) :
    ok d (merge k a b) ∧ val x (merge k a b) = val x a + val x b := by
  induction k generalizing a b with
  | zero => exact join_ok ha hb
  | succ k ih => exact step_ok (f:=merge k) (fun _ _ => ih) ha hb

lemma neg_ok (ha : ok d a) : ok d a.neg ∧ val x a.neg = -val x a := by
  induction a with
  | nil => exact ⟨trivial,(neg_zero).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨h₁,h₂⟩ := ih ha.2
    change ok d (term i n p t.neg) ∧ val x (term i n p t.neg) = _
    exact ⟨⟨ha.1,h₁⟩,by rw [val,h₂,val];ring⟩

lemma scale_ok (c : ℕ) (ha : ok d a) :
    ok d (scale c a) ∧ val x (scale c a) = (c:ℝ)*val x a := by
  induction a with
  | nil => exact ⟨trivial,(mul_zero _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨h₁,h₂⟩ := ih ha.2
    change ok d (term i (p*c) (n*c) (scale c t)) ∧ val x (term i (p*c) (n*c) (scale c t)) = _
    exact ⟨⟨ha.1,h₁⟩,by rw [val,h₂,val,Nat.cast_mul,Nat.cast_mul];ring⟩

end
end Linnik2.Flint.Rows
end

/- FlintProd -/
section
namespace Linnik2.Flint.Rows
noncomputable section
variable {d e i : ℕ} {a b : Rows} {x : Point}

lemma shift_ok (p n : ℕ) (hi : Fits i d) (ha : ok e a) (h : d+e ≤ 15) :
    ok (d+e) (shift i p n a) ∧ val x (shift i p n a) = ((p:ℝ)-n)*mon x i * val x a := by
  induction a with
  | nil => exact ⟨trivial,(mul_zero _).symm⟩
  | term j q m t ih =>
    rw [ok] at ha
    obtain ⟨h₁,h₂⟩ := ih ha.2
    let w := term (i+j) (p*q+n*m) (p*m+n*q) (shift i p n t)
    change ok (d+e) w ∧ val x w = _
    refine ⟨⟨hi.sum ha.1 h,h₁⟩,?_⟩
    unfold w
    rw [val,h₂,val,mon_add hi ha.1 h]
    push_cast
    ring

lemma times_ok (ha : ok d a) (hb : ok e b) (h : d+e ≤ 15) :
    ok (d+e) (times a b) ∧ val x (times a b) = val x a * val x b := by
  induction a with
  | nil => exact ⟨trivial,(zero_mul _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨ht,he⟩ := ih ha.2
    obtain ⟨hs,hs'⟩ := shift_ok (x:=x) p n ha.1 hb h
    obtain ⟨hm,hm'⟩ := merge_ok (x:=x) 32768 hs ht
    refine ⟨hm,hm'.trans ?_⟩
    rw [hs',he,val,add_mul]

lemma norm_bound (hx : Free x) (a : Rows) : |val x a| ≤ (a.norm:ℝ) := by
  induction a with
  | nil => simp [val,norm]
  | term i p n t ih =>
    have ht : |(p:ℝ)-n| ≤ (((p-n)+(n-p):ℕ):ℝ) := by
      rw [Nat.cast_add,abs_le]
      constructor
      · have : (n:ℝ) ≤ (↑(n-p:ℕ):ℝ)+p := by exact_mod_cast (by omega : n ≤ n-p+p)
        linarith only [this,Nat.cast_nonneg (α:=ℝ) (p-n)]
      have : (p:ℝ) ≤ (↑(p-n:ℕ):ℝ)+n := by exact_mod_cast (by omega : p ≤ p-n+n)
      linarith only [this,Nat.cast_nonneg (α:=ℝ) (n-p)]
    rw [val]
    change _ ≤ (((p-n)+(n-p)+t.norm:ℕ):ℝ)
    rw [Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mon_bound hx _)).trans ht

lemma negative_ok (hx : Free x) (h : a.negative = true) : val x a < 0 := by
  cases a with
  | nil => contradiction
  | term i p n t =>
    change Bool.and (Nat.beq i 0) (Nat.ble ((p+t.norm)+1) n) = true at h
    obtain ⟨hi,hn⟩ := Bool.and_eq_true_iff.mp h
    have he := Nat.eq_of_beq_eq_true hi
    have ht : (p:ℝ)+(t.norm:ℝ) < n := by
      exact_mod_cast (show p+t.norm < n from Nat.ble_eq.mp hn)
    rw [val,he,mon_zero]
    linarith only [ht,(le_abs_self _).trans (norm_bound hx t)]

end
end Linnik2.Flint.Rows
end

/- FlintHolds -/
section
namespace Linnik2.Flint
noncomputable section

def Holds (x : Point) (a : Poly) (v : ℝ) :=
  a.deg ≤ 15 → Rows.ok a.deg a.rows ∧ Rows.val x a.rows = v*(unit:ℝ)^a.den

namespace Holds
variable {x : Point} {a b : Poly} {v w : ℝ}

lemma zero : Holds x Poly.zero 0 := by
  intro _
  exact ⟨trivial,(zero_mul _).symm⟩

lemma atom {i : ℕ} (hi : i < 64) : Holds x (Poly.atom i) (x i) := by
  intro _
  change Rows.ok 1 (.term (16^i) 1 0 .nil) ∧ Rows.val x (.term (16^i) 1 0 .nil) = x i * _^0
  refine ⟨⟨?_,trivial⟩,by simp only [Rows.val,mon_atom hi];norm_num⟩
  intro j
  rw [digit_power];split <;> decide

lemma num (i : ℕ) : Holds x (Poly.num i) (i:ℝ) := by
  intro _
  refine ⟨⟨fun k => (digit_zero k).le,trivial⟩,?_⟩
  simp [Poly.num,Rows.val,mon_zero]

lemma unit_pos : 0 < (unit:ℝ) := by norm_num [unit]

lemma lit (i : ℕ) : Holds x (Poly.lit i) ((i:ℝ)/unit) := by
  intro _
  refine ⟨⟨fun k => (digit_zero k).le,trivial⟩,?_⟩
  simp [Poly.lit,Rows.val,mon_zero,div_mul_cancel₀ _ unit_pos.ne']

lemma neg (ha : Holds x a v) : Holds x a.neg (-v) := by
  intro h
  obtain ⟨hk,he⟩ := ha h
  obtain ⟨hs,hs'⟩ := Rows.neg_ok (x:=x) hk
  exact ⟨hs,hs'.trans (by rw [he,neg_mul];rfl)⟩

lemma scalar (ha : Holds x a v) (n : ℕ) : Holds x (a.scalar n) ((n:ℝ)*v) := by
  intro h
  obtain ⟨hk,he⟩ := ha h
  obtain ⟨hs,hs'⟩ := Rows.scale_ok (x:=x) n hk
  exact ⟨hs,hs'.trans (by rw [he,mul_assoc];rfl)⟩

lemma mul (ha : Holds x a v) (hb : Holds x b w) : Holds x (a.mul b) (v*w) := by
  intro h
  change a.deg + b.deg ≤ 15 at h
  obtain ⟨hk,he⟩ := ha (by omega)
  obtain ⟨hl,hf⟩ := hb (by omega)
  obtain ⟨hs,hs'⟩ := Rows.times_ok (x:=x) hk hl h
  refine ⟨hs,hs'.trans ?_⟩
  change _ = _ * _^(a.den+b.den)
  rw [he,hf,pow_add]
  ring

lemma lift (ha : Holds x a v) {n : ℕ} (hn : a.den ≤ n) (h : a.deg ≤ 15) :
    Rows.ok a.deg (a.lift n) ∧ Rows.val x (a.lift n) = v*(unit:ℝ)^n := by
  obtain ⟨hk,he⟩ := ha h
  unfold Poly.lift
  cases e : Nat.beq a.den n with
  | true => obtain rfl := Nat.eq_of_beq_eq_true e; exact ⟨hk,he⟩
  | false =>
    obtain ⟨hs,hs'⟩ := Rows.scale_ok (x:=x) (unit^(n-a.den)) hk
    refine ⟨hs,hs'.trans ?_⟩
    rw [he,Nat.cast_pow,mul_left_comm,←pow_add,Nat.sub_add_cancel hn]

lemma add (ha : Holds x a v) (hb : Holds x b w) : Holds x (a.add b) (v+w) := by
  intro h
  change max a.deg b.deg ≤ 15 at h
  obtain ⟨hk,he⟩ := ha.lift (le_max_left a.den b.den) (le_trans (le_max_left _ _) h)
  obtain ⟨hl,hf⟩ := hb.lift (le_max_right a.den b.den) (le_trans (le_max_right _ _) h)
  obtain ⟨hs,hs'⟩ := Rows.merge_ok (x:=x) 32768 (hk.mono (le_max_left a.deg b.deg))
    (hl.mono (le_max_right a.deg b.deg))
  refine ⟨hs,hs'.trans ?_⟩
  rw [he,hf,add_mul];rfl

lemma negative (ha : Holds x a v) (hx : Free x) (h : a.check = true) : v < 0 := by
  obtain ⟨hd,hr⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := Rows.negative_ok hx hr
  rw [(ha (Nat.ble_eq.mp hd)).2] at h₁
  exact neg_of_mul_neg_left h₁ (pow_nonneg unit_pos.le _)

end Holds
end
end Linnik2.Flint
end

/- FlintValid -/
section
namespace Linnik2.Flint
noncomputable section
variable {x : Point} {s : Stock} {a b : Poly} {v w : ℝ}

def face (k : ℕ) : ℝ :=
  if 64 ≤ k % 128 then -(weight k:ℝ) else (weight k:ℝ)

def coeff (z i : ℕ) : ℝ := face (z / radix ^ i % radix)

lemma Holds.signed (ha : Holds x a v) (k : ℕ) :
    Holds x (Flint.signed k a) (face k * v) := by
  unfold Flint.signed face
  by_cases hk : 64 ≤ k % 128
  · have he : Nat.ble 64 (Nat.mod k 128) = true := Nat.ble_eq.mpr hk
    rw [ite_eq_left hk,neg_mul,he]
    exact (ha.scalar _).neg
  have he : Nat.ble 64 (Nat.mod k 128) = false := by
    cases h : Nat.ble 64 (Nat.mod k 128) with
    | false => rfl
    | true => exact False.elim (hk (Nat.ble_eq.mp h))
  rw [ite_eq_right hk,he]
  exact ha.scalar _

lemma Holds.coef (z i : ℕ) : Holds x (Flint.coef z i) (coeff z i) := by
  have h := (Holds.num (x:=x) 1).signed (z / radix^i % radix)
  rw [Nat.cast_one,mul_one] at h
  exact h

def Represents (x : Point) (p : Poly) := ∃ v, Holds x p v
def Positive (x : Point) (p : Poly) := ∃ v, Holds x p v ∧ 0 ≤ v

lemma Positive.mul (h : Positive x a) (h' : Positive x b) : Positive x (a.mul b) := by
  obtain ⟨v,hv,hn⟩ := h
  obtain ⟨w,hw,hm⟩ := h'
  exact ⟨_,hv.mul hw,mul_nonneg hn hm⟩

lemma Positive.add (h : Positive x a) (h' : Positive x b) : Positive x (a.add b) := by
  obtain ⟨v,hv,hn⟩ := h
  obtain ⟨w,hw,hm⟩ := h'
  exact ⟨_,hv.add hw,add_nonneg hn hm⟩

structure Valid (x : Point) (s : Stock) : Prop where
  term : ∀ i, Represents x (s.term i)
  cut : ∀ i, Positive x (s.cut i)
  energy : Holds x s.energy 0
  gram : ∀ i z, Positive x (s.gram i z)

namespace Valid
open Stock

lemma linear (h : Valid x s) (n k : ℕ) : Represents x (s.linear n k) := by
  induction n generalizing k with
  | zero => exact ⟨_,Holds.zero⟩
  | succ n ih =>
    obtain ⟨_,hu⟩ := h.term (Nat.mod k 256)
    obtain ⟨_,hv⟩ := ih (Nat.div k 1125899906842624)
    exact ⟨_,(hu.signed (Nat.mod (Nat.div k 256) radix)).add hv⟩

lemma prod (h : Valid x s) (n k : ℕ) : Positive x (product s.cut n k) := by
  induction n generalizing k with
  | zero => exact ⟨_,Holds.num 1,Nat.cast_nonneg _⟩
  | succ n ih => exact (h.cut (Nat.mod k 1024)).mul (ih (Nat.div k 1024))

lemma prodTerm (h : Valid x s) (n k : ℕ) : Represents x (product s.term n k) := by
  induction n generalizing k with
  | zero => exact ⟨_,Holds.num 1⟩
  | succ n ih =>
    obtain ⟨_,hu⟩ := h.term (Nat.mod k 1024)
    obtain ⟨_,hv⟩ := ih (Nat.div k 1024)
    exact ⟨_,hu.mul hv⟩

lemma positive (h : Valid x s) (t v : ℕ) : Positive x (s.positive t v) := by
  unfold Stock.positive
  cases Nat.beq t 1 with
  | true => exact ⟨_,Holds.num _,Nat.cast_nonneg _⟩
  | false =>
    cases Nat.beq t 2 with
    | false => exact h.gram _ _
    | true =>
      obtain ⟨w,hw⟩ := h.linear (Nat.mod v 64) (Nat.div v 64)
      exact ⟨_,hw.mul hw,mul_self_nonneg w⟩

lemma payment (h : Valid x s) (k : ℕ) : Positive x (s.payment k) := by
  let n := Nat.mod (Nat.div k 4) 8
  let w := Nat.div k 32
  let v := Nat.div w (Nat.pow 1024 n)
  simp only [Stock.payment]
  cases Nat.beq (Nat.mod k 4) 0 with
  | false => exact (h.prod n w).mul (h.positive (Nat.mod k 4) v)
  | true =>
    obtain ⟨u,hu⟩ := h.prodTerm n w
    exact ⟨_,(h.energy.mul hu).signed v,by simp⟩

lemma collect (h : Valid x s) (n k : ℕ) : Positive x (s.collect n k) := by
  induction n generalizing k with
  | zero => exact h.payment k
  | succ n ih =>
    rw [show s.collect (n+1) k = Bool.rec (motive := fun _ => Poly)
      (Poly.add (s.collect n (Nat.mod (Nat.div k 65536) (Nat.pow 16 (Nat.mod k 65536))))
       (s.collect n (Nat.div (Nat.div k 65536) (Nat.pow 16 (Nat.mod k 65536)))))
      Poly.zero (Nat.beq k 0) from rfl]
    cases Nat.beq k 0 with
    | true => exact ⟨_,Holds.zero,le_rfl⟩
    | false => exact (ih _).add (ih _)

theorem reject (h : Valid x s) (hx : Free x) {n k : ℕ} (hc : s.check n k = true) : False := by
  obtain ⟨_,hp,hn⟩ := h.collect n k
  exact (hp.negative hx hc).not_ge hn

end Valid
end
end Linnik2.Flint
end

/- FlintReg -/
section
namespace Linnik2.Flint
noncomputable section

def Form.read (e : Point) (z : ℕ) : Form → ℝ
  | .id i => e i
  | .num n => n
  | .frac n d => (n:ℝ)/d.d
  | .vector i => coeff z i
  | .neg a => -read e z a
  | .add a b => read e z a + read e z b
  | .mul a b => read e z a * read e z b

variable {x e : Point} {s : ℕ → Poly}

def Models (x e : Point) (s : ℕ → Poly) := ∀ i, Holds x (s i) (e i)

lemma Den.compatible (n : ℕ) (d : Den) :
    (↑(n*(unit/d.d):ℕ):ℝ)/unit = (n:ℝ)/d.d := by
  have h : (↑(unit/d.d:ℕ):ℝ) * d.d = unit := by exact_mod_cast d.exact
  have hn : (d.d:ℝ) ≠ 0 := by
    intro ht
    rw [ht,mul_zero] at h
    exact Holds.unit_pos.ne h
  rw [div_eq_div_iff Holds.unit_pos.ne' hn,Nat.cast_mul,mul_assoc,h]

lemma Form.holds (h : Models x e s) (z : ℕ) (f : Form) :
    Holds x (f.compile s z) (f.read e z) := by
  induction f with
  | id i => exact h i
  | num n => exact Holds.num n
  | frac n d =>
    rw [read,←Den.compatible n d]
    exact Holds.lit _
  | vector i => exact Holds.coef z i
  | neg _ ha => exact ha.neg
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

def All (e : Point) (t : List Form) := ∀ f ∈ t, 0 ≤ f.read e 0
def Grams (e : Point) (t : List Form) := ∀ f ∈ t, ∀ z : ℕ, 0 ≤ f.read e z

lemma lookup_mem (t : List Form) (k : ℕ) : lookup t k = 0 ∨ lookup t k ∈ t := by
  induction t generalizing k with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    cases k with
    | zero => exact Or.inr List.mem_cons_self
    | succ n =>
      rcases ih n with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

lemma read_zero (e : Point) (z : ℕ) : Form.read e z 0 = 0 := by
  change Form.read e z (.num 0) = _
  rw [Form.read,Nat.cast_zero]

structure Register.Sound (e : Point) (r : Register) : Prop where
  cut : All e r.cut
  energy : r.energy.read e 0 = 0
  gram : Grams e r.gram

theorem Register.Sound.valid {r : Register} (h : Sound e r) (hs : Models x e s) :
    Valid x (r.stock s) := by
  constructor
  · intro i
    exact ⟨_,Form.holds hs 0 (lookup r.term i)⟩
  · intro i
    refine ⟨_,Form.holds hs 0 (lookup r.cut i),?_⟩
    rcases lookup_mem r.cut i with h₁|h₁
    · rw [h₁,read_zero]
    exact h.cut _ h₁
  · rw [←h.energy]
    exact Form.holds hs _ _
  intro i z
  refine ⟨_,Form.holds hs z (lookup r.gram i),?_⟩
  rcases lookup_mem r.gram i with h₁|h₁
  · rw [h₁,read_zero]
  exact h.gram _ h₁ z

lemma All.append {t u : List Form} (h : All e t) (h' : All e u) : All e (t++u) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (h f) (h' f)

lemma Grams.append {t u : List Form} (h : Grams e t) (h' : Grams e u) : Grams e (t++u) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (h f) (h' f)

end
end Linnik2.Flint
end

/- FlintRead -/
section
namespace Linnik2.Flint
noncomputable section

namespace Form
variable (y : Point) (z : ℕ)

lemma plus (a b : Form) : read y z (a+b) = read y z a + read y z b := rfl
lemma minus (a b : Form) : read y z (a-b) = read y z a - read y z b := sub_eq_add_neg _ _ |>.symm
lemma opp (a : Form) : read y z (-a) = -read y z a := rfl
lemma prod (a b : Form) : read y z (a*b) = read y z a * read y z b := rfl
lemma sq_read (a : Form) : read y z a.sq = (read y z a)^2 := (pow_two _).symm
lemma cb_read (a : Form) : read y z a.cb = (read y z a)^3 := by rw [cb,prod,prod,pow_succ,pow_two]
lemma numeral (n : ℕ) : read y z (OfNat.ofNat n) = (n:ℝ) := rfl
lemma decimal (n : ℕ) : read y z (dec n) = (n:ℝ)/1000000 := by rw [dec,read];norm_num [d6]
lemma finer (n : ℕ) : read y z (fine n) = (n:ℝ)/10000000000 := by rw [fine,read];norm_num [d10]

lemma id_read (n : ℕ) : read y z (.id n) = y n := rfl
lemma frac_read (n : ℕ) (k : Den) : read y z (.frac n k) = (n:ℝ)/k.d := rfl
lemma vec_read (n : ℕ) : read y z (.vector n) = coeff z n := rfl
lemma r0 : read y z 0 = 0 := by change ((0:ℕ):ℝ) = _;norm_num
lemma r1 : read y z 1 = 1 := by change ((1:ℕ):ℝ) = _;norm_num
lemma r2 : read y z 2 = 2 := by change ((2:ℕ):ℝ) = _;norm_num
lemma r3 : read y z 3 = 3 := by change ((3:ℕ):ℝ) = _;norm_num
lemma r4 : read y z 4 = 4 := by change ((4:ℕ):ℝ) = _;norm_num
lemma r5 : read y z 5 = 5 := by change ((5:ℕ):ℝ) = _;norm_num
lemma r6 : read y z 6 = 6 := by change ((6:ℕ):ℝ) = _;norm_num
lemma r7 : read y z 7 = 7 := by change ((7:ℕ):ℝ) = _;norm_num
lemma r8 : read y z 8 = 8 := by change ((8:ℕ):ℝ) = _;norm_num
lemma r10 : read y z 10 = 10 := by change ((10:ℕ):ℝ) = _;norm_num
lemma r12 : read y z 12 = 12 := by change ((12:ℕ):ℝ) = _;norm_num
lemma r16 : read y z 16 = 16 := by change ((16:ℕ):ℝ) = _;norm_num
lemma r20 : read y z 20 = 20 := by change ((20:ℕ):ℝ) = _;norm_num
lemma r28 : read y z 28 = 28 := by change ((28:ℕ):ℝ) = _;norm_num
lemma r36 : read y z 36 = 36 := by change ((36:ℕ):ℝ) = _;norm_num
lemma r78 : read y z 78 = 78 := by change ((78:ℕ):ℝ) = _;norm_num
end Form

open Lotus
namespace Base
open Form (read plus minus opp prod sq_read cb_read numeral decimal finer)

structure AtRow (y : Point) (R : Bed) (v : ℝ) : Prop where
  d : y 0 = R.delta
  dd : y 1 = R.delta^2
  x : y 2 = R.x
  l : y 3 = R.l
  b : y 4 = R.B
  e : y 5 = R.P
  c : y 6 = R.C
  f : y 7 = R.Q
  u : y 8 = R.U
  r : y 9 = v

variable {y : Point} {R : Bed} {v : ℝ} {z : Zone}

lemma rd_D (h : AtRow y R v) (i : ℕ) : D.read y i = R.D := by
  simp only [D,plus,Form.r1,d,Form.id_read,h.d,Bed.delta]
  ring

lemma rd_A (h : AtRow y R v) (i : ℕ) : A.read y i = R.A := by
  simp only [A,plus,prod,sq_read,Form.r2,decimal,l,x,Form.id_read,h.l,h.x,Bed.A]
  norm_num

lemma rd_first (h : AtRow y R v) : first.read y 0 = Lupin.high R := by
  simp only [first,minus,plus,prod,decimal,l,x,d,dd,u,Form.id_read,h.l,h.x,h.d,h.dd,h.u,Lupin.high]
  norm_num

lemma rd_second (h : AtRow y R v) : second.read y 0 = Lupin.low R := by
  simp only [second,plus,prod,decimal,l,x,d,dd,u,Form.id_read,h.l,h.x,h.d,h.dd,h.u,Lupin.low]
  norm_num

lemma rd_rebate (h : AtRow y R v) : rebate.read y 0 = Lupin.rebate R := by
  simp only [rebate,plus,prod,decimal,x,d,dd,u,Form.id_read,h.x,h.d,h.dd,h.u,Lupin.rebate]
  norm_num

lemma rd_charge (h : AtRow y R v) (hR : R.Legal) (i : ℕ) :
    charge.read y i = 36/512*R.B^2+78/512*R.P^2 := by
  simp only [charge,Form.frac_read,minus,prod,c,f,u,Form.id_read,h.c,h.f,h.u,d512]
  linarith only [hR.sum]

lemma rd_budget (h : AtRow y R v) : budget.read y 0 = R.budget := by
  simp only [budget,plus,prod,decimal,rd_D h,x,l,dd,u,Form.id_read,h.x,h.l,h.dd,h.u,
    Bed.budget,Aspen.budget,Bed.delta]
  norm_num;ring

lemma rd_energy (h : AtRow y R v) (hR : R.Legal) : (u-cost).read y 0 = 0 := by
  simp only [cost,Form.inv,d512,Form.frac_read,minus,prod,plus,Form.r36,Form.r78,Form.r5,Form.r12,sq_read,b,e,c,f,u,
    Form.id_read,h.b,h.e,h.c,h.f,h.u]
  linarith only [hR.sum]

end Base
end
end Linnik2.Flint
end

/- FlintZone -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus
open Lotus.Lupin (Core)
variable {y : Point} {R : Bed} {v : ℝ} {z : Zone}

def Zone.Right (R : Bed) : Zone → Prop
  | .center => Core R
  | .first => ¬Core R ∧ Lupin.low R ≤ Lupin.high R
  | .second => ¬Core R ∧ Lupin.high R ≤ Lupin.low R

lemma zones (R : Bed) : ∃ z, Zone.Right R z := by
  by_cases hc : Core R
  · exact ⟨.center,hc⟩
  rcases le_total (Lupin.low R) (Lupin.high R) with hp | hp
  · exact ⟨.first,hc,hp⟩
  exact ⟨.second,hc,hp⟩

namespace Base
open Form (plus minus opp prod sq_read decimal)

lemma rd_rate (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    (rate z).read y 0 = Lupin.rate R := by
  cases z with
  | center => exact (rd_first h).trans (max_eq_left (Lupin.core_range hR hz).2.2.2.2).symm
  | first => exact (rd_first h).trans (max_eq_left hz.2).symm
  | second => exact (rd_second h).trans (max_eq_right hz.2).symm

lemma rd_slope (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    (slope z).read y 0 = Lupin.slope R := by
  simp only [slope,prod,minus,rd_rate h hR hz,rd_rebate h,rd_budget h,decimal,
    Form.frac_read,d127101,Lupin.slope]
  norm_num
  ring

lemma rd_intensity (y : Point) (hz : Zone.Right R z) :
    (intensity z).read y 0 = Lupin.intensity R := by
  cases z with
  | center => rw [Lupin.intensity_core hz,intensity,decimal];norm_num
  | first => rw [Lupin.intensity_rest hz.1,show intensity .first = dec 235000 from rfl,decimal];norm_num
  | second => rw [Lupin.intensity_rest hz.1,show intensity .second = dec 235000 from rfl,decimal];norm_num

lemma rd_small (h : AtRow y R v) :
    small.read y 0 = 0.022-(R.U+0.073*R.x+0.08*R.delta^2-0.024*R.l) := by
  simp only [small,plus,minus,prod,decimal,x,dd,l,u,Form.id_read,h.x,h.dd,h.l,h.u]
  norm_num;ring

lemma side_ok (h : AtRow y R v) (hz : Zone.Right R z) :
    0 ≤ (side z).read y 0 := by
  cases z with
  | center => rw [side,wider,rd_small h];exact sub_nonneg.mpr hz
  | first => change 0 ≤ (-small).read y 0;rw [opp,rd_small h];exact neg_nonneg.mpr (sub_nonpos.mpr (le_of_not_ge hz.1))
  | second => change 0 ≤ (-small).read y 0;rw [opp,rd_small h];exact neg_nonneg.mpr (sub_nonpos.mpr (le_of_not_ge hz.1))

lemma margin_ok (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    0 ≤ (margin z).read y 0 := by
  cases z
  · change 0 ≤ (first-second).read y 0
    rw [minus,rd_first h,rd_second h]
    exact sub_nonneg.mpr (Lupin.core_range hR hz).2.2.2.2
  · change 0 ≤ (first-second).read y 0
    rw [minus,rd_first h,rd_second h]
    exact sub_nonneg.mpr hz.2
  · change 0 ≤ (second-first).read y 0
    rw [minus,rd_first h,rd_second h]
    exact sub_nonneg.mpr hz.2

lemma priced_ok (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    All y (priced z) := by
  simp only [All,priced,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,rd_slope h hR hz,rd_rate h hR hz]
  exact ⟨Lupin.slope_nn hR,(Lupin.positive hR).le,side_ok h hz,margin_ok h hR hz⟩

end Base
end
end Linnik2.Flint
end

/- FlintRegion -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus
namespace Base
open Form (plus minus opp prod sq_read decimal)
variable {y : Point} {R : Bed} {v : ℝ} {z : Zone}

lemma common_ok (h : AtRow y R v) (hR : R.Legal) :
    All y common := by
  simp only [All,common,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,prod,minus,decimal,sq_read,rd_charge h hR,rd_D h,rd_A h,
    rd_rebate h,rd_budget h,dd,x,u,b,e,c,f,l,Form.id_read,h.dd,h.x,h.u,h.b,h.e,h.c,h.f,h.l]
  have hd : 0 ≤ R.D := le_trans (by norm_num) hR.inner.left.le
  refine ⟨sq_nonneg _,(sq_nonneg _).trans hR.inner.corr,hR.inner.charge,hR.b,hR.p,hR.c,hR.q,?_,
    hd,Lupin.floor_nn hR,?_,sub_nonneg.mpr hR.inner.corr,?_,?_⟩
  · positivity
  · exact sub_nonneg.mpr (by unfold Bed.budget; linarith only [hR.inner.flat])
  · unfold Bed.A
    linarith only [hR.inner.corr,sq_nonneg (R.l+0.27542)]
  exact sub_nonneg.mpr (by linarith only [Lupin.base_le hR])

structure Extent (R : Bed) (a w U X B P L : ℝ) : Prop where
  left : a ≤ R.delta
  right : R.delta ≤ w
  eu : R.U ≤ U
  ex : R.x ≤ X
  norm : -w ≤ a
  eb : 512*U ≤ 36*B^2
  ep : 512*U ≤ 78*P^2
  el : X ≤ L^2
  b : 0 ≤ B
  p : 0 ≤ P
  l : 0 ≤ L

lemma box_ok (y : Point) (hR : R.Legal) (hz : Zone.Right R z) :
    Extent R ((dl z).read y 0) ((dh z).read y 0) ((um z).read y 0) ((xm z).read y 0)
      ((bm z).read y 0) ((em z).read y 0) ((lm z).read y 0) := by
  have ha : -0.85 ≤ R.delta := by unfold Bed.delta;linarith only [hR.inner.left]
  have hb : R.delta ≤ 5.622 := by unfold Bed.delta;linarith only [hR.inner.right]
  cases z with
  | center =>
    obtain ⟨hu,hx,hl,hr,_⟩ := Lupin.core_range hR hz
    change Extent R ((-dec 550000).read y 0) ((dec 550000).read y 0) ((dec 24000).read y 0)
      ((dec 560000).read y 0) ((dec 584238).read y 0) ((dec 396912).read y 0) ((dec 748332).read y 0)
    norm_num [opp,decimal] at hu hx hl hr ⊢
    exact ⟨hl,hr,hu,hx,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  | first | second =>
    change Extent R ((-dec 850000).read y 0) ((dec 5622000).read y 0) ((dec 7197000).read y 0)
      (Form.read y 0 28) ((dec 10117181).read y 0) ((dec 6873271).read y 0) ((dec 5291503).read y 0)
    have hc := hR.inner.high.le
    norm_num [opp,decimal,Form.r28] at ha hb hc ⊢
    exact ⟨ha,hb,hc,hR.inner.first.le,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

lemma Extent.bounds {a w U X B P L : ℝ} (H : Extent R a w U X B P L) (hR : R.Legal) :
    R.B ≤ B ∧ R.P ≤ P ∧ -L ≤ R.l ∧ R.l ≤ L ∧ R.delta^2 ≤ w^2 := by
  have hb : R.B^2 ≤ B^2 := by
    linarith only [hR.sum,hR.c,hR.q,H.eu,H.eb,sq_nonneg R.P]
  have hp : R.P^2 ≤ P^2 := by
    linarith only [hR.sum,hR.c,hR.q,H.eu,H.ep,sq_nonneg R.B]
  have h := abs_le_of_sq_le_sq' (hR.inner.corr.trans (H.ex.trans H.el)) H.l
  refine ⟨le_of_sq_le_sq hb H.b,le_of_sq_le_sq hp H.p,h.1,h.2,?_⟩
  have hl := H.norm.trans H.left
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr H.right)]

lemma limits_ok (h : AtRow y R v) (hR : R.Legal) (hz : Zone.Right R z) :
    All y (limits z) := by
  have H := box_ok y hR hz
  obtain ⟨hb,hp,hl,hr,hd⟩ := H.bounds hR
  simp only [All,limits,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,sq_read,d,dd,x,u,b,e,l,Form.id_read,h.d,h.dd,h.x,h.u,h.b,h.e,h.l]
  refine ⟨sub_nonneg.mpr H.left,sub_nonneg.mpr H.right,sub_nonneg.mpr H.eu,sub_nonneg.mpr H.ex,?_,
    sub_nonneg.mpr hb,sub_nonneg.mpr hp,?_,sub_nonneg.mpr hr,sub_nonneg.mpr hd⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr H.left) (sub_nonneg.mpr H.right)]
  linarith only [hl]

lemma gram_ok (h : AtRow y R v) (hR : R.Legal) : Grams y matrices := by
  simp only [Grams,matrices,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,prod,sq_read,Form.r2,Form.frac_read,Form.vec_read,rd_charge h hR,d512,
    x,b,e,l,Form.id_read,h.x,h.b,h.e,h.l]
  constructor
  · intro z
    linarith only [mul_nonneg (sub_nonneg.mpr hR.inner.corr) (sq_nonneg (coeff z 0)),
      sq_nonneg (R.l*coeff z 0+coeff z 1)]
  intro z
  linarith only [sq_nonneg (R.B*coeff z 0+coeff z 1),sq_nonneg (R.P*coeff z 0+coeff z 2)]

end Base
end
end Linnik2.Flint
end

/- FlintCover -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus

def scaled (n : ℕ) := (n:ℝ)/1000000
lemma scaled_nn (n : ℕ) : 0 ≤ scaled n := by unfold scaled;positivity

lemma Form.scale_read (y : Point) (z n : ℕ) : (dec n).read y z = scaled n := Form.decimal ..

structure Cell.Has (d : Cell) (o : Leaf) : Prop where
  lo : scaled d.lo ≤ o.m
  hi : o.m ≤ scaled d.hi
  vl : scaled d.a ≤ o.V
  vh : o.V ≤ scaled d.b

namespace Plot
variable {p : Plot} {o : Leaf} {R : Bed} {z : Zone}

structure FitsV (p : Plot) (o : Leaf) : Prop where
  lo : scaled p.lo ≤ o.m
  hi : o.m ≤ scaled p.hi
  vl : scaled p.vl ≤ o.V
  vh : o.V ≤ scaled p.vh
  sl : scaled p.sl ≤ o.S
  sm : o.S ≤ scaled p.sm

structure Fits (p : Plot) (o : Leaf) : Prop extends FitsV p o where
  jm : o.J ≤ scaled p.jm
  gm : o.G ≤ scaled p.gm

lemma fitsV (H : p.SafeV) (h : p.toCell.Has o) (P : Aspen.Profile o.m o.V o.J) :
    p.FitsV o := by
  obtain ⟨hv,hw,hs,ht⟩ := H
  have hl := h.lo
  have hr := h.hi
  have h₁ := pow_le_pow_left₀ (scaled_nn _) hl 2
  have h₂ := pow_le_pow_left₀ P.start hr 2
  unfold scaled at hl hr h₁ h₂
  have h₃ : scaled p.vl ≤ o.V := by
    rcases hv with e | e
    · exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num)) h.vl
    have a : 1000000*(p.vl:ℝ) ≤ (p.lo:ℝ)^2 := by exact_mod_cast e
    unfold scaled
    linarith only [a,h₁,P.moment]
  have h₄ : o.V ≤ scaled p.vh := by
    unfold scaled
    rcases hw with e | e | e | e
    · exact le_trans h.vh (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num))
    · exact P.shape.trans (hr.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by norm_num)))
    · have a : (522060:ℝ) ≤ p.vh := by exact_mod_cast e
      linarith only [a,P.second]
    have a : (3283900:ℝ) ≤ p.lo+5*p.vh := by exact_mod_cast e
    linarith only [a,hl,P.fifth]
  refine ⟨h.lo,h.hi,h₃,h₄,?_,?_⟩
  · rcases hs with e|e
    · rw [e]
      simpa [scaled,Leaf.S] using P.moment
    have a : 1000000*(p.sl:ℝ)+(p.hi:ℝ)^2 ≤ 1000000*p.vl := by exact_mod_cast e
    unfold Leaf.S scaled
    unfold scaled at h₃
    linarith only [a,h₂,h₃]
  rcases ht with e|e
  · have a : (250000:ℝ) ≤ p.sm := by exact_mod_cast e
    unfold Leaf.S scaled
    linarith only [a,P.shape,sq_nonneg (o.m-1/2)]
  have a : 1000000*(p.vh:ℝ) ≤ 1000000*p.sm+(p.lo:ℝ)^2 := by exact_mod_cast e
  unfold Leaf.S scaled
  unfold scaled at h₄
  linarith only [a,h₁,h₄]

lemma fits (H : p.Safe z) (h : p.toCell.Has o) (P : Aspen.Profile o.m o.V o.J) :
    p.Fits o := by
  have T := fitsV H.1 h P
  obtain ⟨hj,hg⟩ := H.2.1
  have hl := T.lo
  have hr := T.hi
  have hv := T.vl
  have hs := T.sm
  unfold scaled at hl hr hv hs
  have hJ : o.J ≤ scaled p.jm := by
    unfold scaled
    rcases hj with e|e|e|e|e|e
    · have a : 4*(p.sm:ℝ) ≤ p.jm := by exact_mod_cast e
      unfold Leaf.S at hs
      linarith only [a,hs,P.variance]
    · have a : 5124*(p.hi:ℝ)+794000 ≤ 1000*p.jm+5124*p.vl := by exact_mod_cast e
      linarith only [a,hr,hv,P.path]
    · have a : (265880000:ℝ) ≤ 142*p.jm+500*p.vl := by exact_mod_cast e
      linarith only [a,hv,P.black]
    · have a : (334990000:ℝ) ≤ 177*p.jm+100*p.lo+500*p.vl := by exact_mod_cast e
      linarith only [a,hl,hv,P.white]
    · have a : (235670000:ℝ)+50*p.hi ≤ 145*p.jm+500*p.vl := by exact_mod_cast e
      linarith only [a,hr,hv,P.berry]
    have a : (17907000:ℝ)+15*p.hi ≤ 15*p.jm+50*p.vl := by exact_mod_cast e
    linarith only [a,hr,hv,P.red]
  refine ⟨T,hJ,?_⟩
  have a : 4*(p.sm:ℝ)+3*p.jm ≤ 4*p.gm := by exact_mod_cast hg
  unfold Leaf.G scaled
  unfold scaled at hJ
  linarith only [a,hJ,hs]

end Plot
end
end Linnik2.Flint
end

/- FlintKernel -/
section
namespace Linnik2.Flint
noncomputable section
open Finset
variable {n m : ℕ} {e : Point} {z : ℕ} {A : Table}

def data (n : ℕ) (e : Point) (z : ℕ) (A : Table) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (A i.val j.val).read e z

def Good (e : Point) (n : ℕ) (A : Table) := ∀ z, (data n e z A).PosSemidef

lemma stripe_read (e : Point) (z n : ℕ) (f : ℕ → Form) :
    (stripe n f).read e z = ∑ i : Fin n, (f i).read e z := by
  rw [←Finset.sum_range (fun i => (f i).read e z)]
  induction n with
  | zero => exact (Form.r0 ..).trans (by simp)
  | succ n ih =>
    change (stripe n f+f n).read e z = _
    rw [Form.plus,ih,Finset.sum_range_succ]

lemma real_quad {I : Type} [Fintype I] {M : Matrix I I ℝ} (h : M.PosSemidef) (v : I → ℝ) :
    0 ≤ ∑ i, v i * ∑ j, M i j * v j := by
  simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial] using h.dotProduct_mulVec_nonneg v

lemma quad_ok (h : Good e n A) (z : ℕ) (v : ℕ → Form := Form.vector) :
    0 ≤ (quad n A v).read e z := by
  simp only [quad,stripe_read,Form.prod]
  exact real_quad (h z) (fun i => (v i.val).read e z)

lemma table_good (t : List (List Form))
    (h : ∀ (z : ℕ) (v : Fin n → ℝ), 0 ≤ ∑ i, v i * ∑ j, (table t i.val j.val).read e z * v j) :
    Good e n (table t) := by
  intro z
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply,data,Matrix.of_apply,star_trivial,table,max_comm j.val,
      min_comm j.val]
  intro v
  simpa only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,data,Matrix.of_apply] using h z v

lemma double_origin {I K : Type} [Fintype I] [Fintype K] (M : Matrix I I ℝ)
    (h : M.PosSemidef) (s t : K → I) (v : K → ℝ) :
    0 ≤ ∑ i, v i * ∑ j, (M (s i) (s j)*M (t i) (t j)-M (s i) (t j)*M (t i) (s j))*v j := by
  let p : K ⊕ K → I × I := Sum.elim (fun i => (s i,t i)) (fun i => (t i,s i))
  let u : K ⊕ K → ℝ := Sum.elim v (fun i => -v i)
  have H := real_quad ((h.kronecker h).submatrix p) u
  simp only [Fintype.sum_sum_type,Matrix.submatrix_apply,p,u,Sum.elim_inl,Sum.elim_inr,
    Matrix.kroneckerMap_apply,mul_neg,Finset.sum_neg_distrib] at H
  have hh (i : K) : ∑ j, (M (s i) (s j)*M (t i) (t j)-M (s i) (t j)*M (t i) (s j))*v j =
      (∑ j, M (s i) (s j)*M (t i) (t j)*v j) - ∑ j, M (s i) (t j)*M (t i) (s j)*v j := by
    simp only [sub_mul,Finset.sum_sub_distrib]
  simp_rw [hh]
  let w (i : K) := v i*((∑ j, M (s i) (s j)*M (t i) (t j)*v j) - ∑ j, M (s i) (t j)*M (t i) (s j)*v j)
  have hb : (∑ i, -v i*((∑ j, M (t i) (s j)*M (s i) (t j)*v j) +
      -(∑ j, M (t i) (t j)*M (s i) (s j)*v j))) = ∑ i, w i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,mul_comm (M (t i) _) (M (s i) _)]
    ring
  rw [hb] at H
  simp only [w,←sub_eq_add_neg] at H
  linarith only [H]


lemma wedge_ok (h : Good e n A) (s t : List ℕ)
    (hs : ∀ i : Fin m, s.getD i.val 0 < n) (ht : ∀ i : Fin m, t.getD i.val 0 < n) (z : ℕ) :
    0 ≤ (wedge m A s t).read e z := by
  simp only [wedge,quad,stripe_read,couple,Form.prod,Form.minus,Form.vec_read]
  exact double_origin _ (h z) (fun i => ⟨_,hs i⟩) (fun i => ⟨_,ht i⟩) (fun i => coeff z i.val)

lemma wedge3_ok (h : Good e 3 A) (z : ℕ) : 0 ≤ (wedge3 A).read e z :=
  wedge_ok h _ _ (by decide) (by decide) z

lemma wedge4_ok (h : Good e 4 A) (z : ℕ) : 0 ≤ (wedge4 A).read e z :=
  wedge_ok h _ _ (by decide) (by decide) z

lemma wedge7_ok (h : Good e 7 A) (z : ℕ) : 0 ≤ (wedge7 A).read e z :=
  wedge_ok h _ _ (by decide) (by decide) z

end
end Linnik2.Flint
end

/- FlintSight -/
section
namespace Linnik2.Flint.Stem
noncomputable section
open Lotus
open Form (plus minus prod decimal scale_read)

structure Reads (a : Point) (o : Leaf) (r : ℝ) (i : ℕ) : Prop where
  m : a i = o.m
  V : a (i+1) = o.V
  S : a (i+2) = o.S
  J : a (i+3) = o.J
  H : a (i+4) = o.H
  K : a (i+5) = o.K
  yo : a (i+6) = o.y₀
  wo : a (i+7) = o.w₀
  y : a (i+8) = o.y
  w : a (i+9) = o.w
  B : a (i+10) = max o.B (-0.19*o.S)
  C : a (i+11) = o.C
  L : a (i+12) = o.L
  q : a (i+13) = r

variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma rd_G (h : Reads a o r i) (j : ℕ) : (G i).read a j = o.G := by
  simp only [G,plus,prod,S,J,Form.id_read,h.S,h.J,decimal,Leaf.G]
  norm_num

lemma rd_G2 (h : Reads a o r i) (j : ℕ) : (G2 i).read a j = o.S+2*o.J := by
  simp only [G2,plus,prod,S,J,Form.id_read,h.S,h.J,Form.r2]

lemma rd_R (h : Reads a o r i) (j : ℕ) : (R i).read a j = o.R := by
  simp only [R,minus,y,yo,Form.id_read,h.y,h.yo,Leaf.R]

lemma rd_T (h : Reads a o r i) (j : ℕ) : (T i).read a j = o.T := by
  simp only [T,minus,w,wo,Form.id_read,h.w,h.wo,Leaf.T]

lemma rd_Z (h : Reads a o r i) (hz : Zone.Right D z) :
    (Z i z).read a 0 = o.V+Lupin.intensity D*o.w₀ := by
  simp only [Z,plus,prod,V,wo,Form.id_read,h.V,h.wo,Base.rd_intensity a hz]

lemma fields_ok (h : Reads a o r i) (F : p.Fits o) (P : Aspen.Profile o.m o.V o.J) :
    All a (fields i p) := by
  simp only [All,fields,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r4,scale_read,rd_G h,m,V,J,S,Form.id_read,h.m,h.V,h.S,h.J]
  refine ⟨sub_nonneg.mpr F.lo,sub_nonneg.mpr F.hi,sub_nonneg.mpr F.vl,sub_nonneg.mpr F.vh,
    sub_nonneg.mpr F.sl,sub_nonneg.mpr F.sm,P.nonneg,sub_nonneg.mpr P.variance,sub_nonneg.mpr P.shape,
    sub_nonneg.mpr F.jm,sub_nonneg.mpr F.gm,?_⟩
  unfold Leaf.S
  linarith only [mul_nonneg (sub_nonneg.mpr F.lo) (sub_nonneg.mpr F.hi)]

lemma lines_ok (h : Reads a o r i) (P : Aspen.Profile o.m o.V o.J) : All a (lines i) := by
  simp only [All,lines,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r5,decimal,m,V,J,Form.id_read,h.m,h.V,h.J]
  exact ⟨by linarith only [P.path],by linarith only [P.fifth],by linarith only [P.motion],
    by linarith only [P.black],by linarith only [P.white],by linarith only [P.berry],
    by linarith only [P.red]⟩

lemma ash_ok (h : Reads a o r i) (P : Aspen.Higher o.m o.V o.J o.H) : All a (ash i) := by
  simp only [All,ash,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    minus,prod,decimal,m,V,J,H,Form.id_read,h.m,h.V,h.J,h.H]
  exact ⟨by linarith only [P.first],by linarith only [P.second],by linarith only [P.third],
    by linarith only [P.fourth]⟩

lemma iris_ok (h : Reads a o r i) (P : Iris.Faces o.m o.V o.J o.H o.K) : All a (iris i) := by
  simp only [All,iris,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r2,Form.r5,Form.r6,decimal,m,V,J,H,K,Form.id_read,h.m,h.V,h.J,h.H,h.K]
  exact ⟨by linarith only [P.row1],by linarith only [P.row2],by linarith only [P.row3],
    by linarith only [P.row4],by linarith only [P.row5],by linarith only [P.row6],
    by linarith only [P.row7],by linarith only [P.row8]⟩

lemma square_ok (h : Reads a o r i) (d : Base.AtRow a D v) (E : IrisDual.Layer D o r) :
    All a (square i) := by
  simp only [All,square,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,decimal,rd_G h,J,S,B,C,q,Base.b,Base.e,Form.id_read,h.J,h.S,h.B,h.C,h.q,d.b,d.e]
  have hs := E.base.crown
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs.floor.2.2
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp E.sq.2
  exact ⟨by linarith only [le_max_right o.B (-0.19*o.S)],by linarith only [h₁],
    by linarith only [h₂],hs.abs,E.sq.1,sub_nonneg.mpr h₃,sub_nonneg.mpr h₄⟩

end
end Linnik2.Flint.Stem
end

/- FlintSize -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus
namespace Stem
open Form (plus minus prod decimal scale_read)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {z : Zone}

lemma tilt_ok (P : Aspen.Profile o.m o.V o.J) (H : Between o.V o.w₀)
    (hz : Zone.Right D z) : 0 ≤ o.V+Lupin.intensity D*o.w₀ ∧ o.V+Lupin.intensity D*o.w₀ ≤ 1 := by
  have hv := (sq_nonneg _).trans P.moment
  rcases z with _ | _ | _
  · rw [Lupin.intensity_core hz]
    constructor <;> linarith only [hv,P.second,H.1,H.2]
  all_goals
    rw [Lupin.intensity_rest hz.1]
    constructor <;> linarith only [hv,P.second,H.1,H.2]

lemma shapes_ok (h : Reads a o r i) (E : Rules D o) (hz : Zone.Right D z) :
    All a (shapes i z) := by
  have P := E.crown.profile
  obtain ⟨h₁,h₂⟩ := tilt_ok P E.sq hz
  have hs : 0 ≤ o.S := sub_nonneg.mpr P.moment
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) P.nonneg)
  simp only [All,shapes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r1,decimal,rd_Z h hz,rd_G h,m,V,S,H,K,yo,wo,Form.id_read,
    h.m,h.V,h.S,h.H,h.K,h.yo,h.wo]
  exact ⟨sub_nonneg.mpr E.seq.mid,sub_nonneg.mpr E.seq.tail,E.seq.low,hs,P.start,
    (sq_nonneg _).trans P.moment,hg,h₁,sub_nonneg.mpr h₂,by linarith only [E.sq.1],
    by linarith only [E.sq.2],by linarith only [E.rest.1],by linarith only [E.rest.2]⟩

lemma cubic_cap {C k S t w : ℝ} (hs : 0 ≤ S) (ht : S ≤ t) (hw : 0 ≤ w)
    (hc : C ≤ k*S*Real.sqrt S) (hm : k^2*t ≤ w^2) : C ≤ w*S := by
  have h : k*Real.sqrt S ≤ w := by
    apply le_of_sq_le_sq _ hw
    rw [mul_pow,Real.sq_sqrt hs]
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg k)).trans hm
  exact hc.trans ((by ring : k*S*Real.sqrt S = (k*Real.sqrt S)*S).le.trans
    (mul_le_mul_of_nonneg_right h hs))

lemma bed_max (hD : D.Legal) (hz : Zone.Right D z) : D.U ≤ scaled z.cap := by
  cases z with
  | center =>
    have h := (Lupin.core_range hD hz).1
    norm_num [scaled,Zone.cap] at h ⊢
    exact h
  | first | second =>
    have h := hD.inner.high.le
    norm_num [scaled,Zone.cap] at h ⊢
    exact h

lemma cube_max (hD : D.Legal) (hz : Zone.Right D z) :
    D.C ≤ 102.4*scaled z.cap := by
  linarith only [hD.sum,sq_nonneg D.B,sq_nonneg D.P,hD.q,bed_max hD hz]

lemma tail_cap (hD : D.Legal) (hz : Zone.Right D z) (ho : Crown D o) (F : p.Fits o)
    (H : p.SafeC z) : - (scaled p.cl*o.S) ≤ o.L ∧ o.L ≤ scaled p.cl*o.S := by
  have hs : 0 ≤ o.S := sub_nonneg.mpr ho.profile.moment
  have ht : 102.4*scaled z.cap*scaled p.sm ≤ (scaled p.cl)^2 := by
    have b : 512*(z.cap:ℝ)*p.sm ≤ 5*(p.cl:ℝ)^2 := by exact_mod_cast H.2.2.2
    unfold scaled
    linarith only [b]
  have ha := mul_le_mul (cube_max hD hz) F.sm hs (mul_nonneg (by norm_num) (scaled_nn _))
  refine abs_le_of_sq_le_sq' (ho.cubes.1.trans ?_) (mul_nonneg (scaled_nn _) hs)
  rw [mul_pow]
  exact (by ring : D.C*o.S^3 = D.C*o.S*o.S^2).le.trans
    (mul_le_mul_of_nonneg_right (ha.trans ht) (sq_nonneg _))

lemma bounds_ok (h : Reads a o r i) (hD : D.Legal) (hz : Zone.Right D z)
    (ho : Crown D o) (F : p.Fits o) (H : p.SafeC z) : All a (bounds i p) := by
  have hs : 0 ≤ o.S := sub_nonneg.mpr ho.profile.moment
  have hj := ho.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) hj)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ho.third
  have h₃ := tail_cap hD hz ho F H
  simp only [All,bounds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,scale_read,rd_G h,S,J,C,L,Form.id_read,h.S,h.J,h.C,h.L]
  refine ⟨sub_nonneg.mpr (cubic_cap hs F.sm (scaled_nn _) h₁ ?_),
    sub_nonneg.mpr (cubic_cap hj F.jm (scaled_nn _) h₂ ?_),
    sub_nonneg.mpr (cubic_cap hg F.gm (scaled_nn _) ho.filtered ?_),
    sub_nonneg.mpr h₃.2,by linarith only [h₃.1]⟩
  · have a : 156816*(p.sm:ℝ) ≤ (p.cs:ℝ)^2 := by exact_mod_cast H.1
    unfold scaled
    linarith only [a]
  · have a : 99225*(p.jm:ℝ) ≤ (p.cj:ℝ)^2 := by exact_mod_cast H.2.1
    unfold scaled
    linarith only [a]
  have a : 933156*(p.gm:ℝ) ≤ 100*(p.cg:ℝ)^2 := by exact_mod_cast H.2.2.1
  unfold scaled
  linarith only [a]

end Stem
end
end Linnik2.Flint
end

/- FlintPolar -/
section
namespace Linnik2.Flint
noncomputable section
open Form (sq_read plus prod vec_read)
variable {a b c : ℝ}

def Positive2 (a b c : ℝ) := ∀ x y : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2

lemma positive2 (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b^2 ≤ a*c) : Positive2 a b c := by
  intro x y
  have e : -(2*b*x*y) ≤ a*x^2+c*y^2 := by
    refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hc (sq_nonneg _)))
    linarith only [sq_nonneg (a*x^2-c*y^2),mul_le_mul_of_nonneg_right h (sq_nonneg (x*y))]
  linarith only [e]

lemma Positive2.det (h : Positive2 a b c) : b^2 ≤ a*c := by
  have h₁ : 0 ≤ a := by simpa using h 1 0
  have h₂ : 0 ≤ c := by simpa using h 0 1
  rcases h₁.eq_or_lt with h₁ | h₁
  · rcases h₂.eq_or_lt with h₂ | h₂
    · rw [←h₁,←h₂] at h ⊢
      linarith only [h 1 (-b)]
    apply le_of_mul_le_mul_left _ h₂
    linarith only [h c (-b)]
  apply le_of_mul_le_mul_left _ h₁
  linarith only [h (-b) a]

lemma Positive2.left (h : Positive2 a b c) : 0 ≤ a := by simpa using h 1 0
lemma Positive2.right (h : Positive2 a b c) : 0 ≤ c := by simpa using h 0 1

lemma Positive2.of_left (ha : 0 < a) (h : b^2 ≤ a*c) : Positive2 a b c :=
  positive2 ha.le (nonneg_of_mul_nonneg_right ((sq_nonneg b).trans h) ha) h

lemma bil_read (e : Point) (z : ℕ) (x y w : Form) :
    (bil x y w).read e z = x.read e z*coeff z 0^2+2*y.read e z*coeff z 0*coeff z 1+
      w.read e z*coeff z 1^2 := by simp only [bil,prod,plus,sq_read,vec_read,Form.r2]

lemma tri_read (e : Point) (z : ℕ) (a b c d f g : Form) :
    (tri a b c d f g).read e z = a.read e z*coeff z 0^2+2*b.read e z*coeff z 0*coeff z 1+
      c.read e z*coeff z 1^2+g.read e z*coeff z 2^2+2*d.read e z*coeff z 0*coeff z 2+
      2*f.read e z*coeff z 1*coeff z 2 := by simp only [tri,bil_read,prod,plus,sq_read,vec_read,Form.r2]

lemma rh_read (e : Point) (z : ℕ) : rh.read e z = 0.27542 := by rw [rh,Form.decimal];norm_num

lemma lookup_zero (x : Form) (t : List Form) : lookup (x::t) 0 = x := rfl
lemma lookup_succ (x : Form) (t : List Form) (j : ℕ) : lookup (x::t) (j+1) = lookup t j := rfl

end
end Linnik2.Flint
end

/- FlintMoment -/
section
namespace Linnik2.Flint.Stem
noncomputable section
open Lotus
open Form (minus plus prod sq_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma moment_good (h : Reads a o r i) (d : Base.AtRow a D v) (E : o.Gram D) :
    Good a 4 (moment i) := by
  apply table_good
  intro j t
  simp [Fin.sum_univ_succ,table,List.getD,lookup_zero,lookup_succ]
  simp only [minus,prod,sq_read,rd_R h,rd_T h,rh_read,S,H,m,V,K,yo,wo,Base.l,Base.x,
    Form.id_read,h.S,h.H,h.m,h.V,h.K,h.yo,h.wo,d.l,d.x,Leaf.S]
  linarith only [E (t 0) (t 1) (t 2) (t 3)]

lemma unc_ok (h : Reads a o r i) (d : Base.AtRow a D v) (E : o.Gram D) (j : ℕ) :
    0 ≤ (uncentered i).read a j := by
  simp only [uncentered,prod,plus,vec_read,Form.r2,sq_read,rd_R h,rd_T h,rh_read,
    H,m,V,K,yo,wo,Base.l,Base.x,Form.id_read,h.H,h.m,h.V,h.K,h.yo,h.wo,d.l,d.x]
  linarith only [E (coeff j 1) (coeff j 2) (coeff j 3) (coeff j 4),
    sq_nonneg (coeff j 0+coeff j 1*o.m+coeff j 2*o.V)]

lemma blends_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal) (E : o.Gram D) :
    Grams a (blends i) := by
  simp only [Grams,blends,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,plus,sq_read,Form.r2,Base.d,Base.dd,Base.x,Base.l,Form.id_read,d.d,d.dd,d.x,d.l]
  refine ⟨?_,?_,wedge4_ok (moment_good h d E)⟩
  · intro j
    linarith only [sq_nonneg ((probe i 0).read a j+D.delta*(probe i 8).read a j)]
  intro j
  linarith only [sq_nonneg ((probe i 0).read a j+D.l*(probe i 8).read a j),
    mul_le_mul_of_nonneg_right hD.inner.corr (sq_nonneg ((probe i 8).read a j))]

end
end Linnik2.Flint.Stem
end

/- FlintPlane -/
section
namespace Linnik2.Flint.Stem
noncomputable section
open Lotus
open Form (minus plus prod sq_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

structure Planes (D : Bed) (o : Leaf) : Prop where
  field : o.y^2 ≤ D.A*o.S
  gap : o.R^2 ≤ D.x*o.S
  second : o.w^2 ≤ (o.K-o.V^2)*D.A
  lesser : o.T^2 ≤ (o.K-o.V^2)*D.x
  root : o.w₀^2 ≤ 0.27542^2*(o.K-o.V^2)
  plus : o.y₀^2 ≤ 0.398*(0.398*o.S+o.w₀-2*o.m*o.y₀)
  minus : o.y₀^2 ≤ 0.441*(0.441*o.S-o.w₀+2*o.m*o.y₀)

lemma planes (E : Rules D o) : Planes D o := by
  have h := E.gram
  refine ⟨Positive2.det ?_,Positive2.det ?_,Positive2.det ?_,Positive2.det ?_,
    Positive2.det ?_,?_,?_⟩
  · intro x y
    have t := h y 0 x x
    unfold Leaf.R at t
    unfold Leaf.S Bed.A
    linarith only [t]
  · intro x y
    unfold Leaf.S
    linarith only [h y 0 0 x]
  · intro x y
    have t := h 0 x y y
    unfold Leaf.T at t
    unfold Bed.A
    linarith only [t]
  · intro x y
    linarith only [h 0 x 0 y]
  · intro x y
    linarith only [h 0 y x 0]
  · unfold Leaf.S
    linarith only [E.plus]
  unfold Leaf.S
  linarith only [E.minus]

lemma planar_ok (h : Reads a o r i) (d : Base.AtRow a D v) (E : Rules D o) :
    All a (planar i) := by
  have W := planes E
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp E.crown.first
  simp only [All,planar,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,plus,minus,sq_read,Form.r2,decimal,rh_read,rd_G h,rd_R h,rd_T h,Base.rd_A d,Base.x,
    m,V,S,J,K,y,w,yo,wo,Form.id_read,h.m,h.V,h.S,h.J,h.K,h.y,h.w,h.yo,h.wo,d.x]
  exact ⟨sub_nonneg.mpr W.field,sub_nonneg.mpr W.gap,sub_nonneg.mpr W.second,
    sub_nonneg.mpr W.lesser,sub_nonneg.mpr h₂,sub_nonneg.mpr W.root,by linarith only [W.plus],
    by linarith only [W.minus],by linarith only [h₁],by linarith only [E.crown.osier]⟩

lemma core_ok (h : Reads a o r i) (d : Base.AtRow a D v) (E : Rules D o) :
    Grams a (core i) := by
  have c := E.crown
  have P := c.profile
  have h₁ := (le_min_iff.mp c.first).1
  have h₂ := c.osier
  have h₃ := (planes E).plus
  have h₄ := (planes E).minus
  simp only [Grams,core,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    tri_read,bil_read,prod,minus,plus,sq_read,Form.r1,Form.r2,decimal,rh_read,rd_R h,rd_G h,
    S,J,V,H,K,m,yo,wo,Base.l,Base.x,Form.id_read,h.S,h.J,h.V,h.H,h.K,h.m,h.yo,h.wo,d.l,d.x]
  refine ⟨unc_ok h d E.gram,?_,?_,?_,?_,?_,?_,quad_ok (moment_good h d E.gram),?_,?_⟩
  · intro j
    unfold Leaf.S
    linarith only [E.gram (coeff j 0) 0 (coeff j 1) (coeff j 2)]
  · intro j
    exact positive2 (sub_nonneg.mpr P.shape) (sub_nonneg.mpr E.seq.tail) E.seq.third _ _
  · intro j
    exact positive2 P.start (E.seq.low.trans E.seq.tail) E.seq.first _ _
  · intro j
    exact positive2 (sub_nonneg.mpr (by linarith only [P.last])) (sub_nonneg.mpr E.seq.mid)
      E.seq.second _ _
  · intro j
    exact Positive2.of_left (by norm_num) (by linarith only [h₁]) _ _
  · intro j
    exact Positive2.of_left (by norm_num) (by linarith only [h₂]) _ _
  · intro j
    exact Positive2.of_left (by norm_num) (by linarith only [h₃]) _ _
  intro j
  exact Positive2.of_left (by norm_num) (by linarith only [h₄]) _ _

end
end Linnik2.Flint.Stem
end

/- FlintPrice -/
section
namespace Linnik2.Flint.Stem
noncomputable section
open Lotus
open Form (minus plus prod sq_read cb_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma cotton_ok (h : Reads a o r i) (E : Crown D o) :
    Grams a (cotton i) := by
  have W := E.floor.1
  simp only [Grams,cotton,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    bil_read,prod,minus,Form.r1,Form.r3,Form.r6,Form.r10,decimal,
    J,B,yo,Form.id_read,h.J,h.B,h.yo]
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · linarith only [sq_nonneg (coeff j 0+o.y₀*coeff j 1),mul_le_mul_of_nonneg_right W.one (sq_nonneg (coeff j 1))]
  · linarith only [sq_nonneg (coeff j 0+o.y₀*coeff j 1),mul_le_mul_of_nonneg_right W.three (sq_nonneg (coeff j 1))]
  · linarith only [sq_nonneg (coeff j 0+o.y₀*coeff j 1),mul_le_mul_of_nonneg_right W.six (sq_nonneg (coeff j 1))]
  linarith only [sq_nonneg (coeff j 0+o.y₀*coeff j 1),mul_le_mul_of_nonneg_right W.ten (sq_nonneg (coeff j 1))]

lemma cubic_square {k x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (h : w ≤ k*x*Real.sqrt x) :
    w^2 ≤ k^2*x^3 := by
  apply (pow_le_pow_left₀ hw h 2).trans
  rw [mul_pow,Real.sq_sqrt hx]
  exact le_of_eq (by ring)

lemma cubic_gram {k x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (h : w ≤ k*x*Real.sqrt x) :
    Positive2 x w (k^2*x^2) :=
  positive2 hx (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((cubic_square hx hw h).trans_eq (by ring))

lemma irisC_ok (h : Reads a o r i) (E : Crown D o) :
    Grams a (irisC i) := by
  have hs : 0 ≤ o.S := E.profile.range.2.1.1
  have hj := E.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) hj)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp E.third
  have h₃ := E.filtered
  simp only [Grams,irisC,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    bil_read,prod,sq_read,decimal,rd_G h,J,S,C,Form.id_read,h.J,h.S,h.C]
  norm_num at h₁ h₂ h₃ ⊢
  have t := cubic_gram hs E.abs h₁
  have u := cubic_gram hg E.abs h₃
  have v := cubic_gram hj E.abs h₂
  norm_num at t u v
  exact ⟨fun j => t _ _,fun j => u _ _,fun j => v _ _⟩

lemma plum_form {k s x y B : ℝ} (hk : 0 < k) (hy : 0 ≤ y)
    (hw : y*k ≤ B) (hh : x^2 ≤ y*s^2) : Positive2 B x (1/k*s^2) := by
  apply positive2 ((mul_nonneg hy hk.le).trans hw) (mul_nonneg (by positivity) (sq_nonneg _))
  exact hh.trans ((by field_simp : y*s^2 = y*k*(1/k*s^2)).le.trans
    (mul_le_mul_of_nonneg_right hw (mul_nonneg (by positivity) (sq_nonneg _))))

lemma plum_ok (h : Reads a o r i) (E : Crown D o) :
    Grams a (plum i) := by
  obtain ⟨e,he,hc,h₁,h₂,h₃,h₄⟩ := E.floor.2.1.exists_energy
  simp only [Grams,plum,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    bil_read,prod,plus,minus,sq_read,decimal,rd_G2 h,Form.inv,Form.frac_read,d7,d12,d16,d20,
    J,S,C,B,Form.id_read,h.J,h.S,h.C,h.B]
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · exact plum_form (by norm_num) he (by linarith only [h₁]) hc _ _
  · exact plum_form (by norm_num) he (by linarith only [h₂]) hc _ _
  · exact plum_form (by norm_num) he (by linarith only [h₃]) hc _ _
  exact plum_form (by norm_num) he (by linarith only [h₄]) hc _ _

end
end Linnik2.Flint.Stem
end

/- FlintRest -/
section
namespace Linnik2.Flint.Stem
noncomputable section
open Lotus
open Form (minus plus prod sq_read cb_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

lemma resid_gram {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z^2 ≤ x*y^3) :
    Positive2 x z (y^3) ∧ Positive2 (x*y) z (y^2) :=
  ⟨positive2 hx (pow_nonneg hy _) h,positive2 (mul_nonneg hx hy) (sq_nonneg _)
    (h.trans_eq (by ring))⟩
lemma quad_gram {x y z : ℝ} (hz : 0 ≤ z) (h : z ≤ x*y) : Positive2 (x^2) z (y^2) :=
  positive2 (sq_nonneg _) (sq_nonneg _) ((pow_le_pow_left₀ hz h 2).trans_eq (mul_pow ..))

lemma resid_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (E : IrisDual.Layer D o r) : Grams a (residual i) := by
  have ho := E.base.crown
  have hs : 0 ≤ o.S := ho.profile.range.2.1.1
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) ho.profile.nonneg)
  have H₁ := resid_gram hD.c hs ho.cubes.1
  have H₂ := resid_gram hD.q hg ho.cubes.2
  have H₃ := quad_gram E.sq.1 (le_min_iff.mp E.sq.2).1
  have H₄ := quad_gram E.sq.1 (le_min_iff.mp E.sq.2).2
  simp only [Grams,residual,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    bil_read,prod,sq_read,cb_read,rd_G h,Base.b,Base.e,Base.c,Base.f,
    S,L,q,Form.id_read,h.S,h.L,h.q,d.b,d.e,d.c,d.f]
  exact ⟨fun j => H₁.1 _ _,fun j => H₂.1 _ _,fun j => H₁.2 _ _,fun j => H₂.2 _ _,
    fun j => H₃ _ _,fun j => H₄ _ _⟩

lemma flat_bound {x y s z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y ≤ s) (h : z^2 ≤ x*y^3) :
    z^2 ≤ s^2*y*x := by
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hs 2) (mul_nonneg hy hx)
  linarith only [h,ht]

lemma curves_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (F : p.Fits o) (E : Crown D o) : All a (curves i p) := by
  have hs : 0 ≤ o.S := E.profile.range.2.1.1
  have hj := E.profile.nonneg
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) hj)
  obtain ⟨u,t⟩ := E.cubes
  have e := cubic_square hs E.abs (le_min_iff.mp E.third).1
  have f := cubic_square hg E.abs E.filtered
  have g := cubic_square hj E.abs (le_min_iff.mp E.third).2
  simp only [All,curves,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,minus,sq_read,cb_read,Form.scale_read,rd_G h,Base.c,Base.f,
    S,J,L,C,Form.id_read,h.S,h.J,h.L,h.C,d.c,d.f]
  refine ⟨sub_nonneg.mpr u,sub_nonneg.mpr t,?_,?_,?_,
    sub_nonneg.mpr (flat_bound hD.c hs F.sm u),sub_nonneg.mpr (flat_bound hD.q hg F.gm t)⟩
  · unfold scaled
    linarith only [e]
  · unfold scaled
    linarith only [f]
  unfold scaled
  linarith only [g]

end
end Linnik2.Flint.Stem
end

/- FlintBend -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus
open Form (minus plus prod sq_read cb_read decimal)

lemma spike_max {p : Plot} {o : Leaf} (F : p.Fits o) {k : ℕ} (e : Point) :
    max (2*scaled k*o.m) (2-2*scaled k*o.m) ≤ (spike p k).read e 0 := by
  have h₁ : 2*k*p.hi ≤ Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo) := le_max_left _ _
  have h₂ : 2000000000000 ≤ Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo) + 2*k*p.lo :=
    Nat.sub_le_iff_le_add.mp (le_max_right _ _)
  let b := Nat.max (2*k*p.hi) (2000000000000-2*k*p.lo)
  have ht : 2*(k:ℝ)*p.hi ≤ b := by exact_mod_cast h₁
  have hu : (2000000000000:ℝ) ≤ b+2*(k:ℝ)*p.lo := by exact_mod_cast h₂
  have hi := mul_le_mul_of_nonneg_left F.hi (scaled_nn k)
  have lo := mul_le_mul_of_nonneg_left F.lo (scaled_nn k)
  rw [spike,Form.frac_read]
  change max _ _ ≤ (b:ℝ)/↑(1000000000000:ℕ)
  unfold scaled at hi lo ⊢
  exact max_le (by linarith only [hi,ht]) (by linarith only [lo,hu])

lemma bend_bound {o : Leaf} {D : Bed} {s t u : ℝ} (hD : D.Legal)
    (hj : 0 ≤ o.J) (hm : max t (2-t) ≤ u) (he : s = o.span t) :
    o.bend D t ≤ min (0.15*s) (0.0682*(u^2*o.J)) +
      min (D.B*s) (min (4*D.P*s) (D.P*(s+0.75*(u^2*o.J)))) := by
  subst s
  have hp : 0 ≤ max t (2-t) := by linarith only [le_max_left t (2-t),le_max_right t (2-t)]
  have h₁ : o.motion t ≤ 4*o.span t := min_le_left _ _
  have h₂ : o.motion t ≤ u^2*o.J := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hm 2) hj)
  refine add_le_add (min_le_min le_rfl (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (le_min (min_le_left _ _) ((min_le_right _ _).trans ?_))
  refine le_min ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left h₁ hD.p]
  linarith only [mul_le_mul_of_nonneg_left h₂ hD.p]

lemma six_form {A Z w f g b e u : ℝ} (hw : 0 ≤ w)
    (ha : Z ≤ A+w*(min f g+min b (min e u))) :
    0 ≤ A+w*(f+b)-Z ∧ 0 ≤ A+w*(f+e)-Z ∧ 0 ≤ A+w*(f+u)-Z ∧
    0 ≤ A+w*(g+b)-Z ∧ 0 ≤ A+w*(g+e)-Z ∧ 0 ≤ A+w*(g+u)-Z := by
  have t {x y : ℝ} (hx : min f g ≤ x) (hy : min b (min e u) ≤ y) :
      0 ≤ A+w*(x+y)-Z := sub_nonneg.mpr
    (ha.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hx hy) hw) A))
  have hb := min_le_left b (min e u)
  have he := (min_le_right b (min e u)).trans (min_le_left _ _)
  have hu := (min_le_right b (min e u)).trans (min_le_right _ _)
  exact ⟨t (min_le_left _ _) hb,t (min_le_left _ _) he,t (min_le_left _ _) hu,
    t (min_le_right _ _) hb,t (min_le_right _ _) he,t (min_le_right _ _) hu⟩

lemma six_ok {a : Point} {D : Bed} {v : ℝ} {o : Leaf} {A c w S T : Form} {t u : ℝ}
    (d : Base.AtRow a D v) (hD : D.Legal) (hc : c.read a 0 ≤ o.Y)
    (hw : 0 ≤ w.read a 0) (hy : o.Y ≤ A.read a 0+w.read a 0*o.bend D t)
    (hj : 0 ≤ o.J) (hm : max t (2-t) ≤ u)
    (hs : S.read a 0 = o.span t) (ht : T.read a 0 = u^2*o.J) :
    All a (six A c w S T) := by
  have hb := bend_bound hD hj hm hs
  have h := six_form hw (hc.trans (hy.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb hw) _)))
  simp only [All,six,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    prod,minus,plus,Form.r4,decimal,Base.b,Base.e,Form.id_read,d.b,d.e,ht]
  norm_num at h ⊢
  exact h

end
end Linnik2.Flint
end

/- FlintBill -/
section
namespace Linnik2.Flint.Stem
noncomputable section
open Lotus
open Form (minus plus prod sq_read cb_read decimal scale_read)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone} {t : Task} {f : Bool}

def price (D : Bed) (o : Leaf) (v : ℝ) (t : Task) (f : Bool) :=
  match t with
  | .single => Lupin.rate D
  | .high => o.V*Lupin.rate D
  | .low => 0
  | .pair => if f then Lupin.rate D-(1-o.V)*v else o.V*v

lemma rd_bid (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal) (hz : Zone.Right D z)
    (t : Task) (f : Bool) : (bid i z t f).read a 0 = price D o v t f := by
  cases t <;> cases f <;>
    simp only [bid,price,↓reduceIte,Bool.false_eq_true,prod,minus,Base.rd_rate d hD hz,
      V,Base.r,Form.id_read,h.V,d.r,Form.r1,Form.r0]

lemma fare_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal) (hz : Zone.Right D z)
    (w : price D o v t f ≤ Lupin.duty D o) : (fare i z t f).read a 0 ≤ o.Y := by
  simp only [fare,prod,minus,plus,Base.rd_slope d hD hz,Base.rd_rebate d,
    rd_Z h hz,rd_bid h d hD hz,decimal]
  unfold Lupin.duty at w
  linarith only [w]

lemma rd_bin (h : Reads a o r i) : (bin i).read a 0 = max o.B (-0.19*o.S)+r := by
  simp only [bin,plus,B,q,Form.id_read,h.B,h.q]

lemma rd_cube (h : Reads a o r i) : (cube i).read a 0 = o.total := by
  simp only [cube,plus,C,L,Form.id_read,h.C,h.L,Leaf.total]

lemma rd_cut (h : Reads a o r i) (x : Form) :
    (cut i x).read a 0 = o.span (x.read a 0) := by
  simp only [cut,prod,plus,minus,sq_read,Form.r2,K,V,m,H,Form.id_read,h.K,h.V,h.m,h.H,Leaf.span]

lemma rd_static (h : Reads a o r i) (d : Base.AtRow a D v) (x : Form) (W : ℝ) :
    (static i x).read a 0 + (Form.inv d6s).read a 0*W =
    Larch.fourPay D.D o.m o.V o.y o.w (max o.B (-0.19*o.S)+r) o.total W (x.read a 0) := by
  simp only [static,plus,prod,minus,sq_read,cb_read,Form.r2,Form.inv,Form.frac_read,d2,d6s,
    rd_bin h,rd_cube h,Base.rd_D d,S,m,y,w,Form.id_read,h.S,h.m,h.y,h.w,Larch.fourPay,Leaf.S]
  norm_num
  ring

lemma fourth_ok {c : Form} (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hc : c.read a 0 ≤ o.Y) (F : p.Fits o) (hj : 0 ≤ o.J) (n k : ℕ) (nk : n+k = 1000000)
    (w : o.Y ≤ IrisDual.four D o r (scaled n)) :
    All a (fourth i p c n k) := by
  have hx : (m i*dec n).read a 0 = o.m*scaled n := by
    simp only [prod,scale_read,m,Form.id_read,h.m]
  have ht : (2*(m i-m i*dec n)).read a 0 = 2*(o.m-o.m*scaled n) := by
    rw [prod,Form.r2,minus,hx,m,Form.id_read,h.m]
  have hh : scaled n+scaled k = 1 := by
    have g : (n:ℝ)+k = 1000000 := by exact_mod_cast nk
    unfold scaled
    linarith only [g]
  have hq : 2*(o.m-o.m*scaled n) = 2*scaled k*o.m := by
    linarith only [congrArg (fun s => s*o.m) hh]
  apply six_ok (u:=(spike p k).read a 0) (t:=2*(o.m-o.m*scaled n)) d hD hc _ _ hj
  · rw [hq]
    exact spike_max F a
  · rw [rd_cut h,ht]
  · simp only [prod,sq_read,J,Form.id_read,h.J]
  · norm_num [Form.inv,Form.frac_read,d6s]
  rw [rd_static h d,hx]
  exact w

end
end Linnik2.Flint.Stem
end

/- FlintStencil -/
section
namespace Linnik2.Flint.Stem
noncomputable section
open Lotus
open Form (minus plus prod sq_read cb_read decimal scale_read)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone} {t : Task} {f : Bool} {c : Form}

lemma rd_third (h : Reads a o r i) (d : Base.AtRow a D v) :
    (third i).read a 0 =
    Larch.threePay D.D o.m o.y (max o.B (-0.19*o.S)+r) o.total := by
  simp only [third,plus,prod,sq_read,cb_read,decimal,rd_bin h,rd_cube h,Base.rd_D d,
    m,y,Form.id_read,h.m,h.y,Larch.threePay]
  norm_num;ring

lemma rd_more (h : Reads a o r i) (d : Base.AtRow a D v) :
    (more i).read a 0 =
    Larch.extraPay D.D o.m o.y (max o.B (-0.19*o.S)+r) o.total := by
  simp only [more,plus,minus,prod,sq_read,cb_read,Form.r1,Form.r3,decimal,
    rd_bin h,rd_cube h,Base.rd_D d,m,y,Form.id_read,h.m,h.y,Larch.extraPay]
  norm_num;ring

lemma rd_rise (h : Reads a o r i) (d : Base.AtRow a D v) (W : ℝ) :
    (rise i).read a 0+(Form.inv d12).read a 0*W =
    Larch.plusPay D.D o.m o.V o.y o.w (max o.B (-0.19*o.S)+r) o.total W := by
  simp only [rise,plus,minus,prod,sq_read,cb_read,Form.r1,Form.r3,decimal,Form.inv,
    Form.frac_read,d12,d6s,rd_bin h,rd_cube h,Base.rd_D d,m,V,y,w,Form.id_read,
    h.m,h.V,h.y,h.w,Larch.plusPay]
  norm_num;ring

lemma extra_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hc : c.read a 0 ≤ o.Y)
    (F : p.Fits o) (w : IrisDual.Limit D o r) : 0 ≤ (extra i p c).read a 0 := by
  unfold extra
  split
  next g =>
    have hm : (1000000:ℝ) ≤ 3*p.lo := by exact_mod_cast g
    have hl := F.lo
    unfold scaled at hl
    have ht : 1/3 ≤ o.m := by linarith only [hl,hm]
    rw [minus,rd_more h d]
    exact sub_nonneg.mpr (hc.trans (w.edge ht))
  exact (Form.r0 ..).ge

lemma last_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hc : c.read a 0 ≤ o.Y) (F : p.Fits o) (E : IrisDual.Layer D o r) : All a (last i p c) := by
  unfold last
  split
  next g =>
    have hm : (375000:ℝ) ≤ p.lo := by exact_mod_cast g
    have hl := F.lo
    unfold scaled at hl
    have ht : 3/8 ≤ o.m := by linarith only [hl,hm]
    apply six_ok (t:=-1/2) (u:=2.5) d hD hc _ _ E.base.crown.profile.nonneg
    · norm_num
    · rw [rd_cut h,Form.opp,decimal];norm_num
    · simp only [prod,sq_read,decimal,J,Form.id_read,h.J];norm_num
    · norm_num [Form.inv,Form.frac_read,d12]
    rw [rd_rise h d]
    exact E.high.plus ht
  simp [All,Form.r0]

lemma menu_ok (h : Reads a o r i) (d : Base.AtRow a D v) (hD : D.Legal)
    (hz : Zone.Right D z) (F : p.Fits o) (E : IrisDual.Layer D o r)
    (w : price D o v t f ≤ Lupin.duty D o) : All a (menu i p z t f) := by
  have hc := fare_ok h d hD hz w
  have hj := E.base.crown.profile.nonneg
  have u := fourth_ok h d hD hc F hj
  unfold menu
  refine ((((((u 0 1000000 (by decide) ?_).append
    (u 160000 840000 (by decide) ?_)).append (u 330000 670000 (by decide) ?_)).append
    (u 500000 500000 (by decide) ?_)).append ?_).append (last_ok h d hD hc F E)).append ?_
  · norm_num [scaled];exact E.high.a
  · have h₁ := E.high.b
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · have h₁ := E.high.c
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · have h₁ := E.high.d
    norm_num [scaled] at h₁ ⊢
    exact h₁
  · simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      minus,rd_third h d]
    exact ⟨sub_nonneg.mpr (hc.trans E.high.three),extra_ok h d hc F E.high⟩
  simp only [All,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    minus,Base.rd_D d]
  exact sub_nonneg.mpr (hc.trans E.high.cap)

end
end Linnik2.Flint.Stem
end

/- FlintReal -/
section
namespace Linnik2.Flint
noncomputable section
namespace Band

def mid : Band → ℝ
  | .centered _ => 0
  | .interval l u => ((l:ℝ)+u)/2000000

def radius : Band → ℝ
  | .centered n => scaled n
  | .interval l u => (↑(u-l : ℕ) : ℝ)/2000000

def origin (z : Zone) (p q : Plot) (i : ℕ) := (block z p q i).mid
def width (z : Zone) (p q : Plot) (i : ℕ) :=
  if i=47 then (1:ℝ)/10000000000 else (block z p q i).radius

def clamp (y : ℝ) := max (-1) (min 1 y)
def xval (z : Zone) (p q : Plot) (e : Point) : Point :=
  fun i => if i < 64 then clamp ((e i-origin z p q i)/width z p q i) else 0

def seen (z : Zone) (p q : Plot) (e : Point) : Point :=
  fun i => (chart z p q i).read (xval z p q e) 0

variable {z : Zone} {p q : Plot} {e : Point} {i n l u : ℕ}

lemma open_box (z : Zone) (p q : Plot) (e : Point) : Free (xval z p q e) := by
  intro i
  unfold xval
  split
  · exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  simp

lemma mapped (z : Zone) (p q : Plot) (e : Point) : Models (xval z p q e) (seen z p q e) (axis z p q) := by
  intro i
  apply Form.holds
  intro j
  unfold atoms
  split
  next h => exact Holds.atom h
  next h =>
    rw [show xval z p q e j = 0 from ite_eq_right h]
    exact Holds.zero

lemma clamp_law {v r x : ℝ} (h : |v-x| ≤ r) : x+r*clamp ((v-x)/r) = v := by
  have hv := abs_le.mp h
  rcases ((abs_nonneg _).trans h).eq_or_lt with hr | hr
  · rw [←hr,zero_mul,add_zero]
    linarith only [hv.1,hv.2,hr]
  have h₁ : -1 ≤ (v-x)/r := (le_div_iff₀ hr).mpr (by linarith only [hv.1])
  have h₂ : (v-x)/r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith only [hv.2])
  rw [clamp,min_eq_right h₂,max_eq_right h₁,mul_div_cancel₀ _ hr.ne',add_sub_cancel]

lemma unscaled (z : Zone) (p q : Plot) (e : Point) (i : ℕ) :
    (raw z p q i).read (xval z p q e) 0 =
    origin z p q i + width z p q i*xval z p q e i := by
  unfold raw origin width
  split
  next h =>
    subst i
    have he : (block z p q 47).mid = 0 := rfl
    rw [he,Form.prod,Form.finer,Form.id_read]
    norm_num
  next h =>
    cases block z p q i with
    | centered n => rw [form,Form.prod,Form.id_read,Form.scale_read,mid,radius,zero_add]
    | interval n m =>
      rw [form,Form.plus,Form.prod,Form.id_read,Form.frac_read,Form.frac_read,mid,radius]
      norm_num [dMid]

lemma restore (hi : i < 64) (h : |e i-origin z p q i| ≤ width z p q i) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  rw [unscaled,show xval z p q e i = _ from ite_eq_left hi]
  exact clamp_law h

lemma raw_centered (hi : i < 64) (hn : i ≠ 47) (hb : block z p q i = .centered n)
    (h : |e i| ≤ scaled n) : (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore hi
  rw [origin,width,ite_eq_right hn,hb,mid,radius,sub_zero]
  exact h

lemma raw_interval (hi : i < 64) (hn : i ≠ 47) (hb : block z p q i = .interval l u)
    (hl : scaled l ≤ e i) (hu : e i ≤ scaled u) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore hi
  rw [origin,width,ite_eq_right hn,hb,mid,radius]
  unfold scaled at hl hu
  have h : l ≤ u := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hl,hu])
  rw [Nat.cast_sub h,abs_le]
  constructor <;> linarith only [hl,hu]

lemma primary (hi : i < 64) (h₁ : i ≠ 1) (h₂ : i ≠ 12) (h₃ : i ≠ 26)
    (hn : i ≠ 47) (hb : block z p q i = .centered n)
    (h : |e i| ≤ scaled n) : seen z p q e i = e i := by
  simp only [seen,chart,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃]
  exact raw_centered hi hn hb h

end Band
end
end Linnik2.Flint
end

/- FlintRack -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus
namespace Band
variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ}

def rad (z : Zone) (i : ℕ) := ((base z).getD i (.centered 0)).radius

structure Rack (D : Bed) (z : Zone) (v : ℝ) : Prop where
  d : |D.delta| ≤ rad z 0
  x : D.x ≤ rad z 2
  l : |D.l| ≤ rad z 3
  b : D.B ≤ rad z 4
  P : D.P ≤ rad z 5
  c : D.C ≤ rad z 6
  f : D.Q ≤ rad z 7
  u : D.U ≤ rad z 8
  r : v ≤ rad z 9

lemma rate_bound (hD : D.Legal) (hz : Zone.Right D z) :
    Lupin.rate D ≤ rad z 9 := by
  have he := Base.box_ok (fun _ => 0) hD hz
  have hl := (he.bounds hD).2.2.2.1
  have hd := he.right
  have hq := (he.bounds hD).2.2.2.2
  have hx := he.ex
  cases z with
  | center =>
    rw [Lupin.rate,max_eq_left (Lupin.core_range hD hz).2.2.2.2]
    unfold Lupin.high
    change D.l ≤ (dec 748332).read (fun _ => 0) 0 at hl
    change D.delta ≤ (dec 550000).read (fun _ => 0) 0 at hd
    change D.delta^2 ≤ ((dec 550000).read (fun _ => 0) 0)^2 at hq
    change D.x ≤ (dec 560000).read (fun _ => 0) 0 at hx
    change _ ≤ scaled 250000
    simp only [Form.decimal] at hl hd hq hx
    unfold scaled
    linarith only [hl,hd,hq,hx,hD.inner.charge]
  | first | second =>
    change D.l ≤ (dec 5291503).read (fun _ => 0) 0 at hl
    change D.delta ≤ (dec 5622000).read (fun _ => 0) 0 at hd
    change D.delta^2 ≤ ((dec 5622000).read (fun _ => 0) 0)^2 at hq
    change _ ≤ scaled 12000000
    simp only [Form.decimal] at hl hd hq
    unfold scaled Lupin.rate Lupin.high Lupin.low
    apply max_le <;> linarith only [hl,hd,hq,hD.inner.first,hD.inner.charge,hD.inner.high]

lemma row_box (hD : D.Legal) (hz : Zone.Right D z) (hv : v ≤ Lupin.rate D) :
    Rack D z v := by
  have E := Base.box_ok (fun _ => 0) hD hz
  obtain ⟨hb,hp,hl,hr,_⟩ := E.bounds hD
  have hd := abs_le.mpr ⟨E.norm.trans E.left,E.right⟩
  have hw := abs_le.mpr ⟨hl,hr⟩
  have hc := Stem.cube_max hD hz
  have hf : D.Q ≤ (512/12)*scaled z.cap := by
    linarith only [hD.sum,sq_nonneg D.B,sq_nonneg D.P,hD.c,Stem.bed_max hD hz]
  have hu := E.eu
  have hx := E.ex
  refine ⟨hd.trans ?_,hx.trans ?_,hw.trans ?_,hb.trans ?_,hp.trans ?_,hc.trans ?_,hf.trans ?_,
    hu.trans ?_,hv.trans (rate_bound hD hz)⟩
  all_goals cases z <;> norm_num [Base.dh,Base.xm,Base.lm,Base.bm,Base.em,Base.um,Base.wider,
    Form.decimal,Form.r28,rad,base,List.getD,radius,scaled,Zone.cap]

lemma raw_row {i : ℕ} (hi : i < 10) (hz : ((base z).getD i (.centered 0)).mid = 0)
    (h : |e i| ≤ rad z i) :
    (raw z p q i).read (xval z p q e) 0 = e i := by
  apply restore (by omega)
  rw [origin,width,ite_eq_right (by omega : i ≠ 47),block,ite_eq_left hi,hz,sub_zero]
  exact h

lemma row_seen (p q : Plot) (hD : D.Legal) (hz : Zone.Right D z) (h : Base.AtRow e D v)
    (hv : 0 ≤ v) (hr : v ≤ Lupin.rate D) : Base.AtRow (seen z p q e) D v := by
  have E := row_box hD hz hr
  have hd : (raw z p q 0).read (xval z p q e) 0 = D.delta :=
    (raw_row (z:=z) (e:=e) (i:=0) (by decide) (by cases z <;> rfl) (by rw [h.d];exact E.d)).trans h.d
  refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (raw z p q 0).sq.read (xval z p q e) 0 = _
    rw [Form.sq_read,hd]
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=2) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.x,abs_of_nonneg ((sq_nonneg _).trans hD.inner.corr)];exact E.x)).trans h.x
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=3) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.l];exact E.l)).trans h.l
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=4) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.b,abs_of_nonneg (hD.b)];exact E.b)).trans h.b
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=5) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.e,abs_of_nonneg (hD.p)];exact E.P)).trans h.e
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=6) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.c,abs_of_nonneg (hD.c)];exact E.c)).trans h.c
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=7) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.f,abs_of_nonneg (hD.q)];exact E.f)).trans h.f
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=8) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.u,abs_of_nonneg (hD.inner.charge)];exact E.u)).trans h.u
  · exact (raw_row (z:=z) (p:=p) (q:=q) (i:=9) (by decide) (by cases z <;> rfl)
      (e:=e) (by rw [h.r,abs_of_nonneg (hv)];exact E.r)).trans h.r

end Band
end
end Linnik2.Flint
end

/- FlintPot -/
section
namespace Linnik2.Flint
noncomputable section
namespace Band
open Lotus
variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ} {o : Leaf} {r : ℝ}

structure Pot (o : Leaf) (z : Zone) (r : ℝ) : Prop where
  J : |o.J| ≤ scaled 1000000
  H : |o.H| ≤ scaled 530000
  K : |o.K| ≤ scaled 530000
  yo : |o.y₀| ≤ scaled 138000
  wo : |o.w₀| ≤ scaled 138000
  y : |o.y| ≤ scaled (norm z)
  w : |o.w| ≤ scaled (norm z)
  B : |max o.B (-0.19*o.S)| ≤ scaled 50000
  C : |o.C| ≤ scaled 50000
  L : |o.L| ≤ scaled (tail z)
  q : |r| ≤ scaled (top z)

lemma pot_ranges (hD : D.Legal) (hz : Zone.Right D z) :
    D.A ≤ 4*(scaled (norm z))^2 ∧ D.C ≤ 64*(scaled (tail z))^2 ∧ D.B ≤ 4*scaled (top z) := by
  have E := row_box hD hz (le_refl _)
  have h₁ := E.x
  have h₂ := (abs_le.mp E.l).2
  have h₃ := E.c
  have h₄ := E.b
  unfold Bed.A
  cases z <;> norm_num [rad,base,List.getD,radius,scaled,norm,tail,top] at h₁ h₂ h₃ h₄ ⊢ <;>
    exact ⟨by linarith only [h₁,h₂],by linarith only [h₃],by linarith only [h₄]⟩

lemma pot_aux {b T x : ℝ} {n : ℕ} (h : x^2 ≤ T*b) (ht : T ≤ 4*scaled n^2)
    (hb : b ≤ 1/4) (hn : 0 ≤ T) : |x| ≤ scaled n := by
  apply abs_le.mpr
  apply abs_le_of_sq_le_sq' _ (scaled_nn _)
  linarith only [h,ht,mul_le_mul_of_nonneg_left hb hn]

lemma pot (hD : D.Legal) (hz : Zone.Right D z) (E : IrisDual.Layer D o r) : Pot o z r := by
  obtain ⟨ha,hc,hb⟩ := pot_ranges hD hz
  have h := E.base.crown
  have P := h.profile
  have U := E.base.seq
  have M := Stem.planes E.base
  have hs : 0 ≤ o.S := P.range.2.1.1
  have ht : o.S ≤ 1/4 := P.range.2.1.2
  have hK : o.K-o.V^2 ≤ 1/4 := by linarith only [U.tail,U.mid,sq_nonneg (o.V-1/2)]
  have hA : 0 ≤ D.A := by unfold Bed.A;linarith only [hD.inner.corr,sq_nonneg (D.l+0.27542)]
  have hr : 0.27542^2 ≤ 4*(scaled 138000)^2 := by norm_num [scaled]
  refine ⟨?_,?_,?_,pot_aux (le_min_iff.mp h.first).2 hr ht (sq_nonneg _),
    pot_aux M.root hr hK (sq_nonneg _),pot_aux M.field ha ht hA,
    pot_aux (M.second.trans_eq (mul_comm ..)) ha hK hA,?_,?_,?_,?_⟩
  · rw [abs_of_nonneg P.nonneg]
    norm_num [scaled]
    exact P.range.2.2.2.2
  · rw [abs_of_nonneg (U.low.trans U.tail)]
    unfold scaled
    linarith only [U.mid,P.second]
  · rw [abs_of_nonneg U.low]
    unfold scaled
    linarith only [U.tail,U.mid,P.second]
  · rw [abs_le]
    unfold scaled
    exact ⟨by linarith only [ht,le_max_right o.B (-0.19*o.S)],
      by linarith only [ht,(le_min_iff.mp h.floor.2.2).1]⟩
  · have H := Stem.cubic_square hs h.abs (le_min_iff.mp h.third).1
    apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (scaled_nn _)
    unfold scaled
    linarith only [H,pow_le_pow_left₀ hs ht 3]
  · apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (scaled_nn _)
    linarith only [h.cubes.1,hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht 3) hD.c]
  rw [abs_of_nonneg E.sq.1]
  linarith only [(le_min_iff.mp E.sq.2).1,hb,mul_le_mul_of_nonneg_left ht hD.b]

end Band
end
end Linnik2.Flint
end

/- FlintStem -/
section
namespace Linnik2.Flint
noncomputable section
namespace Band
open Lotus
variable {z : Zone} {p q b : Plot} {e : Point} {D : Bed} {v : ℝ} {o : Leaf} {r : ℝ} {i : ℕ}

def Place (p q b : Plot) (i : ℕ) := (i=10 ∧ b=p) ∨ (i=24 ∧ b=q)

lemma at_start (pos : Place p q b i) (h : Stem.Reads e o r i) (F : b.Fits o) (z : Zone) :
    seen z p q e i = o.m ∧ seen z p q e (i+1) = o.V ∧ seen z p q e (i+2) = o.S := by
  have hi : i=10 ∨ i=24 := pos.imp And.left And.left
  have hm : (raw z p q i).read (xval z p q e) 0 = o.m := by
    rw [←h.m]
    exact raw_interval (l:=b.lo) (u:=b.hi) (by omega) (by omega)
      (by rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
      (by rw [h.m]; exact F.lo) (by rw [h.m]; exact F.hi)
  have hv : (raw z p q (i+1)).read (xval z p q e) 0 = o.V := by
    rw [←h.V]
    exact raw_interval (l:=b.vl) (u:=b.vh) (by omega) (by omega)
      (by rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
      (by rw [h.V]; exact F.vl) (by rw [h.V]; exact F.vh)
  have c : chart z p q i = raw z p q i := by rcases hi with rfl|rfl <;> rfl
  have d : chart z p q (i+1) = raw z p q (i+1) := by rcases hi with rfl|rfl <;> rfl
  have g : chart z p q (i+2) = raw z p q (i+1)-(raw z p q i).sq := by
    rcases hi with rfl|rfl <;> rfl
  simp only [seen,c,d,g,Form.minus,Form.sq_read,hm,hv,Leaf.S,and_self]

set_option maxHeartbeats 1200000 in
lemma stem_seen (pos : Place p q b i) (h : Stem.Reads e o r i) (F : b.Fits o)
    (hD : D.Legal) (hz : Zone.Right D z) (E : IrisDual.Layer D o r) :
    Stem.Reads (seen z p q e) o r i := by
  have hi : i=10 ∨ i=24 := pos.imp And.left And.left
  have W := pot hD hz E
  obtain ⟨hm,hv,hs⟩ := at_start pos h F z
  refine ⟨hm,hv,hs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine (primary (n:=1000000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.J
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.J]
    exact W.J
  · refine (primary (n:=530000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.H
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.H]
    exact W.H
  · refine (primary (n:=530000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.K
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.K]
    exact W.K
  · refine (primary (n:=138000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.yo
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.yo]
    exact W.yo
  · refine (primary (n:=138000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.wo
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.wo]
    exact W.wo
  · refine (primary (n:=norm z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.y
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.y]
    exact W.y
  · refine (primary (n:=norm z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.w
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.w]
    exact W.w
  · refine (primary (n:=50000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.B
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.B]
    exact W.B
  · refine (primary (n:=50000) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.C
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.C]
    exact W.C
  · refine (primary (n:=tail z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.L
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.L]
    exact W.L
  · refine (primary (n:=top z) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_).trans h.q
    · rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [h.q]
    exact W.q

end Band
end
end Linnik2.Flint
end

/- FlintSolo -/
section
namespace Linnik2.Flint
noncomputable section
open Lotus

def rowValues (D : Bed) (v : ℝ) :=
  [D.delta,D.delta^2,D.x,D.l,D.B,D.P,D.C,D.Q,D.U,v]
def leafValues (o : Leaf) (r : ℝ) :=
  [o.m,o.V,o.S,o.J,o.H,o.K,o.y₀,o.w₀,o.y,o.w,max o.B (-0.19*o.S),o.C,o.L,r]
def point (D : Bed) (v : ℝ) (o o' : Leaf) (r r' : ℝ) (l : List ℝ) : Point :=
  fun i => if i<10 then (rowValues D v).getD i 0 else
    if i<24 then (leafValues o r).getD (i-10) 0 else
    if i<38 then (leafValues o' r').getD (i-24) 0 else l.getD (i-38) 0

variable {z : Zone} {p q : Plot} {e : Point} {D : Bed} {v : ℝ} {o o' : Leaf} {r r' : ℝ}
variable {l : List ℝ} {t : Task} {i : ℕ} {f : Bool}

lemma at_point : Base.AtRow (point D v o o' r r' l) D v := by constructor <;> rfl
lemma left_point : Stem.Reads (point D v o o' r r' l) o r 10 := by constructor <;> rfl
lemma right_point : Stem.Reads (point D v o o' r r' l) o' r' 24 := by constructor <;> rfl

lemma Base.cut_ok (h : AtRow e D v) (hD : D.Legal) (hz : Zone.Right D z)
    (hv : 0 ≤ v) (hr : v ≤ Lupin.rate D) (t : Task) : All e (cut z t) := by
  refine (((common_ok h hD).append (limits_ok h hD hz)).append (priced_ok h hD hz)).append ?_
  cases t <;> simp [chargeRows,All,r,Form.id_read,h.r,hv,Form.minus,rd_rate h hD hz,hr]

namespace Stem
lemma tests_ok (h : Reads e o r i) (d : Base.AtRow e D v) (hD : D.Legal)
    (hz : Zone.Right D z) (E : IrisDual.Layer D o r) (H : p.Safe z) (F : p.Fits o)
    (w : price D o v t f ≤ Lupin.duty D o) : All e (tests i p z t f) := by
  have c := E.base.crown
  exact (((((((((fields_ok h F c.profile).append (lines_ok h c.profile)).append (ash_ok h c.extra)).append
    (iris_ok h E.cuts)).append (square_ok h d E)).append (shapes_ok h E.base hz)).append
    (bounds_ok h hD hz c F H.2.2)).append (planar_ok h d E.base)).append
    (curves_ok h d hD F c)).append (menu_ok h d hD hz F E w)

lemma matrices_ok (h : Reads e o r i) (d : Base.AtRow e D v) (hD : D.Legal)
    (E : IrisDual.Layer D o r) : Grams e (matrices i) := by
  have c := E.base.crown
  exact (((((core_ok h d E.base).append (cotton_ok h c)).append (irisC_ok h c)).append
    (plum_ok h c)).append (resid_ok h d hD E)).append (blends_ok h d hD E.base.gram)

end Stem

def Excluded (z : Zone) (t : Task) (c : Cell) :=
  ∀ D : Bed, D.Legal → Zone.Right D z → ∀ (o : Leaf) (r : ℝ), IrisDual.Layer D o r →
    c.Has o → Stem.price D o 0 t true ≤ Lupin.duty D o → False

lemma solo_check {n k : ℕ} (hp : p.Safe z) (hk : (soloBook z t p).check n k = true) :
    Excluded z t p.toCell := by
  intro D hD hz o r E C w
  have F := Plot.fits hp C E.base.crown.profile
  let a := point D 0 o o r r []
  let b := Band.seen z p p a
  have hr := (Lupin.positive hD).le
  have d : Base.AtRow b D 0 := Band.row_seen p p hD hz at_point le_rfl hr
  have h : Stem.Reads b o r 10 := Band.stem_seen (Or.inl ⟨rfl,rfl⟩) left_point F hD hz E
  have g : Register.Sound b (solo z t p) :=
    ⟨(Base.cut_ok d hD hz le_rfl hr t).append (Stem.tests_ok h d hD hz E hp F w),
      Base.rd_energy d hD,(Base.gram_ok d hD).append (Stem.matrices_ok h d hD E)⟩
  exact (g.valid (Band.mapped z p p a)).reject (Band.open_box z p p a) hk

end
end Linnik2.Flint
end
