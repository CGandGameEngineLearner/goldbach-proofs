import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletLaw
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletBook
-- SPDX-License-Identifier: Apache-2.0

/- YfTilt -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet
variable {o : Leaf} {D : Bed}

lemma padded {v x t : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (ht : t^2 ≤ v*x) :
    0 ≤ 0.702*v+t+125/351*x := by
  have h : t^2 ≤ (0.702*v+125/351*x)^2 := by
    linarith only [ht,sq_nonneg (0.702*v-125/351*x)]
  have a : 0 ≤ 0.702*v+125/351*x := by positivity
  linarith only [(abs_le_of_sq_le_sq' h a).1]

lemma padded_pair (E : Rules D o) :
    0 ≤ 1.1*o.V+o.w+125/351*o.X-(0.398*o.V+o.w₀) ∧
    0 ≤ 1.1*(1-o.V)-o.w+125/351*(D.x-o.X)-(0.398*(1-o.V)-o.w₀) := by
  have P := E.crown.profile
  have hv := (sq_nonneg _).trans P.moment
  have a := padded hv E.range.1 E.x₃
  have b := padded (by linarith only [P.second] : 0 ≤ 1-o.V)
    (sub_nonneg.mpr E.range.2) (by rw [neg_sq];exact E.x₄ : (-o.T)^2 ≤ (1-o.V)*(D.x-o.X))
  unfold Leaf.T at a b
  exact ⟨by linarith only [a],by linarith only [b]⟩

lemma pick_range (E : Rules D o) : Z D o 1.1 ∈ Set.Icc (0:ℝ) 1 := by
  have P := E.crown.profile
  have hv := (sq_nonneg _).trans P.moment
  have hx := E.range.1.trans E.range.2
  obtain ⟨a,b⟩ := padded_pair E
  have hd : 0 < (1.1:ℝ)+Aspen.pad 1.1*D.x := by
    norm_num [Aspen.pad]
    positivity
  unfold Z
  refine ⟨div_nonneg ?_ hd.le,(div_le_iff₀ hd).mpr ?_⟩
  · norm_num [Aspen.pad]
    linarith only [a,E.sq.1,hv]
  norm_num [Aspen.pad]
  linarith only [b,E.sq.2,P.second]

end
end Linnik2.VioletLedger
end

/- YfDigits -/
section
namespace Linnik2.VioletLedger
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
end Linnik2.VioletLedger
end

/- YfRows -/
section
namespace Linnik2.VioletLedger.Rows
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

lemma mergeRows_ok (ha : ok d a) (hb : ok d b) :
    ok d (mergeRows a b) ∧ val x (mergeRows a b) = val x a + val x b := by
  have h : ∀ l r, mergeRows l r = step mergeRows l r := by
    intro l r
    cases l with
    | nil => rfl
    | term i p n t => cases r <;> rfl
  induction a generalizing b with
  | nil => exact ⟨hb,(zero_add _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    induction b with
    | nil => exact ⟨⟨ha.1,ha.2⟩,(add_zero _).symm⟩
    | term j q m u iu =>
      rw [ok] at hb
      rw [h]
      by_cases hij : i ≤ j
      · have he : Nat.ble i j = true := Nat.ble_eq.mpr hij
        by_cases hij' : i = j
        · subst j
          obtain ⟨h₁,h₂⟩ := ih ha.2 hb.2
          simp only [step,he,Nat.beq_refl,ok,val,h₂]
          have ca (r s : ℕ) : ((Nat.add r s:ℕ):ℝ) = r+s := Nat.cast_add _ _
          exact ⟨⟨ha.1,h₁⟩,by rw [ca,ca];ring⟩
        have hn : Nat.beq i j = false := by
          cases e : Nat.beq i j with
          | false => rfl
          | true => exact False.elim (hij' (Nat.eq_of_beq_eq_true e))
        obtain ⟨h₁,h₂⟩ := ih (b:=term j q m u) ha.2 ⟨hb.1,hb.2⟩
        simp only [step,he,hn,ok,val,h₂]
        exact ⟨⟨ha.1,h₁⟩,by ring⟩
      have he : Nat.ble i j = false := by
        cases e : Nat.ble i j with
        | false => rfl
        | true => exact False.elim (hij (Nat.ble_eq.mp e))
      obtain ⟨h₁,h₂⟩ := iu hb.2
      simp only [step,he,ok,val,h₂]
      exact ⟨⟨hb.1,h₁⟩,by ring⟩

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
end Linnik2.VioletLedger.Rows
end

/- YfProd -/
section
namespace Linnik2.VioletLedger.Rows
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


lemma quad_ok (ha : ok d a) (h : d+d ≤ 15) :
    ok (d+d) a.quad ∧ val x a.quad = val x a * val x a := by
  induction a with
  | nil => exact ⟨trivial,(zero_mul _).symm⟩
  | term i p n t ih =>
    rw [ok] at ha
    obtain ⟨ht,he⟩ := ih ha.2
    obtain ⟨hs,hs'⟩ := shift_ok (x:=x) (p+p) (n+n) ha.1 ha.2 h
    obtain ⟨hm,hm'⟩ := mergeRows_ok (x:=x) hs ht
    let w := term (i+i) (p*p+n*n) (2*(p*n))
        (mergeRows (shift i (p+p) (n+n) t) t.quad)
    change ok (d+d) w ∧ val x w = _
    refine ⟨⟨ha.1.sum ha.1 h,hm⟩,?_⟩
    unfold w
    rw [val,hm',hs',he,val,mon_add ha.1 ha.1 h]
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
    obtain ⟨hm,hm'⟩ := mergeRows_ok (x:=x) hs ht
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
end Linnik2.VioletLedger.Rows
end

/- YfHolds -/
section
namespace Linnik2.VioletLedger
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


lemma quad (ha : Holds x a v) : Holds x (Stock.square a) (v*v) := by
  intro h
  change a.deg + a.deg ≤ 15 at h
  obtain ⟨hk,he⟩ := ha (by omega)
  obtain ⟨hs,hs'⟩ := Rows.quad_ok (x:=x) hk h
  refine ⟨hs,hs'.trans ?_⟩
  change _ = _ * _^(a.den+a.den)
  rw [he,pow_add]
  ring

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
  obtain ⟨hs,hs'⟩ := Rows.mergeRows_ok (x:=x) (hk.mono (le_max_left a.deg b.deg))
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
end Linnik2.VioletLedger
end

/- YfValid -/
section
namespace Linnik2.VioletLedger
noncomputable section
variable {x : Point} {s : Stock} {a b : Poly} {v w : ℝ}

def face (k : ℕ) : ℝ :=
  if 64 ≤ k % 128 then -(weight k:ℝ) else (weight k:ℝ)

def coeff (z i : ℕ) : ℝ := face (z / radix ^ i % radix)

lemma Holds.signed (ha : Holds x a v) (k : ℕ) :
    Holds x (VioletLedger.signed k a) (face k * v) := by
  unfold VioletLedger.signed face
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

lemma Holds.coef (z i : ℕ) : Holds x (VioletLedger.coef z i) (coeff z i) := by
  have h := (Holds.num (x:=x) 1).signed (z / radix^i % radix)
  rw [Nat.cast_one,mul_one] at h
  change Holds x (Bool.rec (motive := fun _ => Poly)
    (VioletLedger.signed (z / radix^i % radix) (Poly.num 1)) Poly.zero (Nat.beq (z / radix^i % radix) 0))
    (face (z / radix^i % radix))
  cases e : Nat.beq (z / radix^i % radix) 0 with
  | false => exact h
  | true =>
    rw [Nat.eq_of_beq_eq_true e]
    have hh : face 0 = 0 := by norm_num [face,weight]
    rw [hh]
    exact Holds.zero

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
      exact ⟨_,hw.quad,mul_self_nonneg w⟩

lemma payment (h : Valid x s) (k : ℕ) : Positive x (s.payment k) := by
  let n := Nat.mod (Nat.div k 4) 8
  let w := Nat.div k 32
  let v := Nat.div w (Nat.pow 1024 n)
  simp only [Stock.payment]
  cases Nat.beq (Nat.mod k 4) 0 with
  | false =>
    cases h₀ : Nat.beq n 0 with
    | true => exact h.positive (Nat.mod k 4) v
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
end Linnik2.VioletLedger
end

/- YfReg -/
section
namespace Linnik2.VioletLedger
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
end Linnik2.VioletLedger
end

/- YfRead -/
section
namespace Linnik2.VioletLedger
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

open Lotus.Violet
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
  simp only [budget,plus,prod,decimal,rd_D h,x,dd,u,Form.id_read,h.x,h.dd,h.u,
    Bed.budget,Aspen.Violet.budget,Bed.delta]
  norm_num

lemma rd_energy (h : AtRow y R v) (hR : R.Legal) : (u-cost).read y 0 = 0 := by
  simp only [cost,Form.inv,d512,Form.frac_read,minus,prod,plus,Form.r36,Form.r78,Form.r5,Form.r12,sq_read,b,e,c,f,u,
    Form.id_read,h.b,h.e,h.c,h.f,h.u]
  linarith only [hR.sum]

end Base
end
end Linnik2.VioletLedger
end

/- YfZone -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet
open Lotus.Violet.Lupin (Core)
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
  | first => rw [Lupin.intensity_rest hz.1,show intensity .first = dec 0 from rfl,decimal];norm_num
  | second => rw [Lupin.intensity_rest hz.1,show intensity .second = dec 0 from rfl,decimal];norm_num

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
end Linnik2.VioletLedger
end

/- YfRegion -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet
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
    linarith only [hR.inner.corr,sq_nonneg (R.l+0.17240)]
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
end Linnik2.VioletLedger
end

/- YfCover -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet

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
end Linnik2.VioletLedger
end

/- YfSight -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (plus minus prod decimal scale_read)

def adj (x : ℝ) (o : Leaf) :=
  (1.1*o.V+o.w+Aspen.pad 1.1*o.X)/(1.1+Aspen.pad 1.1*x)-o.V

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
  B : a (i+10) = max o.B (-0.051*o.S)
  C : a (i+11) = o.C
  L : a (i+12) = o.L
  q : a (i+13) = r
  adj_eq : a (slot i) = adj (a 2) o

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

lemma rd_j (h : Reads a o r i) (d : Base.AtRow a D v) (k : ℕ) :
    (j i).read a k = Lotus.Violet.Z D o 1.1-o.V := by
  rw [j,Form.id_read,h.adj_eq,d.x]
  rfl

lemma rd_pick (h : Reads a o r i) (d : Base.AtRow a D v) (k : ℕ) :
    (pick i).read a k = Lotus.Violet.Z D o 1.1 := by
  rw [pick,plus,rd_j h d,V,Form.id_read,h.V]
  ring

lemma rd_Z (h : Reads a o r i) (d : Base.AtRow a D v) (hz : Zone.Right D z) :
    (Z i z).read a 0 = o.V+0.5*(Lotus.Violet.Z D o 1.1-o.V)+Lupin.intensity D*o.w₀ := by
  simp only [Z,plus,prod,V,wo,Form.id_read,h.V,h.wo,Base.rd_intensity a hz,rd_j h d,decimal]
  norm_num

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
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs.second
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp E.sq.2
  have he : max o.B (-0.051*o.S) = o.B := max_eq_left (by linarith only [hs.floor])
  rw [he]
  exact ⟨by linarith only [hs.floor],by linarith only [h₁],
    by linarith only [h₂],hs.abs,E.sq.1,sub_nonneg.mpr h₃,sub_nonneg.mpr h₄⟩

end
end Linnik2.VioletLedger.Stem
end

/- YfSize -/
section
namespace Linnik2.VioletLedger
noncomputable section
open Lotus.Violet
namespace Stem
open Form (plus minus prod decimal scale_read)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {z : Zone}

lemma tilt_ok (E : Rules D o) (hz : Zone.Right D z) :
    let a := o.V+0.5*(Lotus.Violet.Z D o 1.1-o.V)+Lupin.intensity D*o.w₀
    0 ≤ a ∧ a ≤ 1 := by
  have P := E.crown.profile
  have hv := (sq_nonneg _).trans P.moment
  have H := E.sq
  obtain ⟨h₀,h₁⟩ := pick_range E
  dsimp only
  rcases z with _ | _ | _
  · rw [Lupin.intensity_core hz]
    constructor <;> linarith only [hv,P.second,H.1,H.2,h₀,h₁]
  all_goals
    rw [Lupin.intensity_rest hz.1]
    constructor <;> linarith only [hv,P.second,h₀,h₁]

lemma shapes_ok {v : ℝ} (h : Reads a o r i) (d : Base.AtRow a D v) (E : Rules D o) (hz : Zone.Right D z) :
    All a (shapes i z) := by
  have P := E.crown.profile
  obtain ⟨h₁,h₂⟩ := tilt_ok E hz
  have hs : 0 ≤ o.S := sub_nonneg.mpr P.moment
  have hg : 0 ≤ o.G := add_nonneg hs (mul_nonneg (by norm_num) P.nonneg)
  simp only [All,shapes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    plus,minus,prod,Form.r1,decimal,rd_Z h d hz,rd_G h,m,V,S,H,K,yo,wo,Form.id_read,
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
  · have a : 8242641*(p.sm:ℝ) ≤ 100*(p.cs:ℝ)^2 := by exact_mod_cast H.1
    unfold scaled
    linarith only [a]
  · have a : 43264*(p.jm:ℝ) ≤ (p.cj:ℝ)^2 := by exact_mod_cast H.2.1
    unfold scaled
    linarith only [a]
  have a : 33131536*(p.gm:ℝ) ≤ 10000*(p.cg:ℝ)^2 := by exact_mod_cast H.2.2.1
  unfold scaled
  linarith only [a]

end Stem
end
end Linnik2.VioletLedger
end

/- YfKernel -/
section
namespace Linnik2.VioletLedger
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
end Linnik2.VioletLedger
end

/- YfPolar -/
section
namespace Linnik2.VioletLedger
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

lemma rh_read (e : Point) (z : ℕ) : rh.read e z = 0.17240 := by rw [rh,Form.decimal];norm_num

lemma lookup_zero (x : Form) (t : List Form) : lookup (x::t) 0 = x := rfl
lemma lookup_succ (x : Form) (t : List Form) (j : ℕ) : lookup (x::t) (j+1) = lookup t j := rfl

end
end Linnik2.VioletLedger
end

/- YfMoment -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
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
end Linnik2.VioletLedger.Stem
end

/- YfPlane -/
section
namespace Linnik2.VioletLedger.Stem
noncomputable section
open Lotus.Violet
open Form (minus plus prod sq_read vec_read decimal)
variable {a : Point} {o : Leaf} {r : ℝ} {i : ℕ} {p : Plot}
variable {D : Bed} {v : ℝ} {z : Zone}

structure Planes (D : Bed) (o : Leaf) : Prop where
  field : o.y^2 ≤ D.A*o.S
  gap : o.R^2 ≤ D.x*o.S
  second : o.w^2 ≤ (o.K-o.V^2)*D.A
  lesser : o.T^2 ≤ (o.K-o.V^2)*D.x
  root : o.w₀^2 ≤ 0.17240^2*(o.K-o.V^2)
  plus : o.y₀^2 ≤ 0.225*(0.225*o.S+o.w₀-2*o.m*o.y₀)
  minus : o.y₀^2 ≤ 0.271*(0.271*o.S-o.w₀+2*o.m*o.y₀)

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
end Linnik2.VioletLedger.Stem
end
