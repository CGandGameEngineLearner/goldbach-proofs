import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R03
-- SPDX-License-Identifier: Apache-2.0
/- Adapted from BlueLinnikTwoPowerShiftsModThreeUnequal at 26e6688ad7eb.
   RidgeField. Integer tables are written in hexadecimal where shorter. -/

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from the Meranti encoding and averaging proofs of
   BlueLinnikTwoPowerShiftsModThreeUnequal, LinnikLedger076 and
   LinnikLedger077 at 26e6688ad7eb. The orbit series here is evaluated
   directly by orderRun. Use relabeling modulo three to reuse equal means. -/

/- MerantiBase -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]

lemma radix_eq (w : ℕ) : radix w = 2^w := by
  change (1:ℕ) <<< w = _
  rw [Nat.shiftLeft_eq,one_mul]
lemma ceiling_eq (k : ℕ) : ceiling k = 2^k-1 := by
  simp only [ceiling,radix_eq,Nat.sub_eq]

lemma ceiling_add (k : ℕ) : ceiling k + 1 = 2^k := by
  rw [ceiling_eq,Nat.sub_add_cancel (Nat.one_le_two_pow)]

lemma small_cut (h : x ≤ m+m) : cut m x ≤ m := by
  unfold cut
  cases he : Nat.ble m x
  · have hh : ¬m ≤ x := fun hi => Bool.false_ne_true (he.symm.trans (Nat.ble_eq.mpr hi))
    exact le_of_not_ge hh
  · change x-m ≤ m
    omega

lemma cut_val (m x : ℕ) : (cut m x : ZMod m) = (x:ZMod m) := by
  unfold cut
  cases he : Nat.ble m x
  · rfl
  · change ((x-m:ℕ) : ZMod m) = _
    rw [Nat.cast_sub (Nat.ble_eq.mp he),ZMod.natCast_self,sub_zero]

lemma fold_eq (k x : ℕ) : foldAt k (ceiling k) x =
    cut (ceiling k) (x % 2^k+x/2^k) := by
  change cut (ceiling k) ((x &&& ceiling k) + (x >>> k)) = _
  rw [ceiling_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiWrap -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
lemma window_unit (k : ℕ) : (2 : ZMod (ceiling k))^k = 1 := by
  rw [←Nat.cast_ofNat,←Nat.cast_pow,←ceiling_add,Nat.cast_add,ZMod.natCast_self,
    Nat.cast_one,zero_add]

lemma fold_small (hx : x ≤ ceiling k * ceiling k) :
    foldAt k (ceiling k) x ≤ ceiling k := by
  rw [fold_eq]
  have he := ceiling_add k
  apply small_cut
  have hp : 0 < 2^k := by positivity
  refine Nat.add_le_add (by have := Nat.mod_lt x hp; omega) ?_
  have hh : x / 2^k < ceiling k + 1 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    exact hx.trans_lt <| Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  exact Nat.le_of_lt_succ hh

lemma fold_val (k x : ℕ) :
    (foldAt k (ceiling k) x : ZMod (ceiling k)) = (x:ZMod (ceiling k)) := by
  rw [fold_eq,cut_val,Nat.cast_add]
  have ht := congrArg (fun u : ℕ => (u:ZMod (ceiling k))) (Nat.mod_add_div x (2^k))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,window_unit,one_mul] at ht
  exact ht

lemma shelf_eq (w m : ℕ) : shelf w m + 1 = radix w ^ m := by
  rw [shelf,ceiling_add,pow_mul,radix_eq]

lemma rad_unit (w m : ℕ) : (radix w : ZMod (shelf w m)) ^ m = 1 := by
  rw [←Nat.cast_pow,←shelf_eq,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiStore -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
def char (j t : ZMod m) := ZMod.stdAddChar (j*t)

lemma char_add (i j t : ZMod m) : char (i+j) t = char i t * char j t := by
  rw [char,add_mul,AddChar.map_add_eq_mul,char,char]

def digit (w : ℕ) (j : ZMod m) := (radix w:ZMod (shelf w m)) ^ j.val

omit [NeZero m] in
lemma digit_nat (w n : ℕ) :
    digit w (n : ZMod m) = (radix w:ZMod (shelf w m)) ^ n := by
  rw [digit,ZMod.val_natCast]
  conv_rhs => rw [←Nat.mod_add_div n m,pow_add,pow_mul,rad_unit,one_pow,mul_one]

lemma digit_add (i j : ZMod m) :
    digit w (i+j) = digit w i * digit w j := by
  rw [←ZMod.natCast_zmod_val i,←ZMod.natCast_zmod_val j,←Nat.cast_add,digit_nat,digit_nat,
    digit_nat,pow_add]

def pack (w : ℕ) (u : I → ZMod m) (c : I → ℤ) := ∑ i, (c i : ZMod (shelf w m))*digit w (u i)
def tune (u : I → ZMod m) (c : I → ℤ) (t : ZMod m) := ∑ i, (c i : ℂ)*char (u i) t
def weight (c : I → ℤ) := ∑ i, (c i).natAbs

structure Stores (w : ℕ) (x a : ℕ) (F : ZMod m → ℂ) : Prop where
  small : x ≤ shelf w m
  series : ∃ (ι : Type) (_ : Fintype ι) (u : ι → ZMod m) (c : ι → ℤ),
    weight c ≤ a ∧ (x:ZMod (shelf w m)) = pack w u c ∧ F = tune u c

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiAdd -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}

lemma Stores.raise (h : Stores w x a F) (hab : a ≤ b) : Stores w x b F := by
  obtain ⟨hs,ι,hi,u,c,hc,hp,ht⟩ := h
  exact ⟨hs,ι,hi,u,c,hc.trans hab,hp,ht⟩

lemma Stores.add (h : Stores w x a F) (h' : Stores w y b G) :
    Stores w (plus (shelf w m) x y) (a+b) (fun t => F t+G t) := by
  refine ⟨small_cut (Nat.add_le_add h.small h'.small),?_⟩
  obtain ⟨ι,hi,u,c,hc,hp,rfl⟩ := h.series
  obtain ⟨κ,hj,v,d,hd,hq,rfl⟩ := h'.series
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim u v,Sum.elim c d,?_,?_,?_⟩
  · simpa only [weight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using
      Nat.add_le_add hc hd
  · change (cut (shelf w m) (x+y) : ZMod (shelf w m)) = _
    rw [cut_val,Nat.cast_add,hp,hq]
    simp only [pack,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  · funext t
    simp only [tune,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

lemma Stores.neg (h : Stores w x a F) :
    Stores w (opp (shelf w m) x) a (fun t => -F t) := by
  refine ⟨Nat.sub_le _ _,?_⟩
  obtain ⟨ι,hi,u,c,hc,hp,rfl⟩ := h.series
  refine ⟨ι,hi,u,fun i => -c i,?_,?_,?_⟩
  · simpa only [weight,Int.natAbs_neg] using hc
  · change ((shelf w m - x:ℕ) : ZMod (shelf w m)) = _
    rw [Nat.cast_sub h.small,ZMod.natCast_self,zero_sub,hp]
    simp only [pack,Int.cast_neg,neg_mul,sum_neg_distrib]
  · funext t
    simp only [tune,Int.cast_neg,neg_mul,sum_neg_distrib]

lemma Stores.sub (h : Stores w x a F) (h' : Stores w y b G) :
    Stores w (minus (shelf w m) x y) (a+b) (fun t => F t-G t) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiMul -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
lemma Stores.mul (h : Stores w x a F) (h' : Stores w y b G) :
    Stores w (cross (w*m) (shelf w m) x y) (a*b) (fun t => F t*G t) := by
  refine ⟨fold_small (Nat.mul_le_mul h.small h'.small),?_⟩
  obtain ⟨ι,hi,u,c,hc,hp,rfl⟩ := h.series
  obtain ⟨κ,hj,v,d,hd,hq,rfl⟩ := h'.series
  refine ⟨κ × ι,inferInstance,fun i => u i.2+v i.1,fun i => c i.2*d i.1,?_,?_,?_⟩
  · simpa only [weight,Fintype.sum_prod_type,Int.natAbs_mul,mul_sum,sum_mul] using
      Nat.mul_le_mul hc hd
  · change (foldAt (w*m) (ceiling (w*m)) (x*y) : ZMod (ceiling (w*m))) = _
    rw [fold_val,Nat.cast_mul]
    change (x:ZMod (shelf w m))*y = _
    rw [hp,hq]
    simp only [pack,Fintype.sum_prod_type,Int.cast_mul,digit_add,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · funext t
    simp only [tune,Fintype.sum_prod_type,Int.cast_mul,char_add,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiRoot -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}

lemma radix_pos (w : ℕ) : 0 < radix w := by rw [radix_eq]; positivity

lemma bead_eq (w a : ℕ) : bead w a = radix w ^ a := by
  change radix (w*a) = _
  rw [radix_eq,radix_eq,pow_mul]

omit [NeZero m] in
lemma center_eq {u v : ℤ} (h : (u:ZMod m) = (v:ZMod m)) (hv : 2*|v| < (m:ℤ)) :
    center m u = v := by
  have he := (ZMod.intCast_eq_intCast_iff' (u+(m:ℤ)/2) (v+(m:ℤ)/2) m).mp
    (by rw [Int.cast_add,h,Int.cast_add])
  have h₁ := le_abs_self v
  have h₂ := neg_le_abs v
  rw [center,he,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiRaw -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
def raw (w : ℕ) := ∑ i, d i * ((radix w:ℤ) ^ (u i).val)

def low := ∑ i, if u i = 0 then d i else 0

omit [NeZero m] in
lemma raw_cast (w : ℕ) : (raw u d w : ZMod (shelf w m)) = pack w u d := by
  simp only [raw,pack,digit,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

lemma raw_bound (w : ℕ) :
    |raw u d w| ≤ (weight d:ℤ) * ((radix w:ℤ) ^ (m-1)) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [weight,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,Int.natCast_natAbs,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (radix w:ℤ))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast radix_pos w)
    (Nat.le_sub_one_of_lt (u i).val_lt)) (abs_nonneg _)

omit [NeZero m] in
lemma low_bound : |low u d| ≤ (weight d:ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [weight,Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split <;> simp

lemma raw_low (w : ℕ) : (raw u d w:ZMod (radix w)) = (low u d:ZMod (radix w)) := by
  simp only [raw,low,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_self]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i h
    rw [h,ZMod.val_zero,pow_zero,mul_one]
  · rename_i h
    rw [zero_pow (fun hz => h <| by rw [←ZMod.natCast_zmod_val (u i),hz,Nat.cast_zero]),mul_zero,Int.cast_zero]

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiRead -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)

lemma safe (h : 2*a+2 ≤ radix w) :
    2*(a*(radix w)^(m-1)) < shelf w m := by
  have hm := NeZero.pos m
  have hp : 0 < (radix w)^(m-1) := pow_pos (radix_pos _) _
  have he := Nat.mul_le_mul_right ((radix w)^(m-1)) h
  rw [add_mul,mul_assoc,←pow_succ',Nat.sub_add_cancel hm,←shelf_eq w m] at he
  omega

lemma recover (hw : 2*weight d+2 ≤ radix w) (hx : (x:ZMod (shelf w m)) = pack w u d) :
    extract w m x = low u d := by
  have h₁ : center (shelf w m) (x:ℤ) = raw u d w := by
    refine center_eq (by rw [Int.cast_natCast,hx,raw_cast]) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (raw_bound u d w) (by norm_num)) ?_
    exact_mod_cast safe (m:=m) hw
  rw [extract,h₁]
  refine center_eq (raw_low u d w) ?_
  have he := low_bound u d
  omega

lemma char_sum (j : ZMod m) :
    ∑ t, char j t = if j = 0 then (m:ℂ) else 0 := by
  split
  · rename_i h
    simp [h,char,ZMod.card]
  · rename_i h
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

lemma tune_sum : ∑ t, tune u d t = (m:ℂ)*(low u d:ℂ) := by
  simp only [tune,low,Int.cast_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_sum,char_sum]
  split <;> simp [mul_comm]

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiTrace -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
lemma Stores.sum (h : Stores w x a F) (hw : 2*a+2 ≤ radix w) :
    ∑ t, F t = (m:ℂ)*(extract w m x:ℂ) := by
  obtain ⟨ι,hi,u,c,hc,hp,rfl⟩ := h.series
  rw [tune_sum,recover u c (by omega) hp]

lemma Stores.mean (h : Stores w x a F) (hw : 2*a+2 ≤ radix w) :
    (𝔼 t, F t) = (extract w m x:ℂ) := by
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,h.sum hw,mul_comm,mul_div_cancel_right₀ _ hm]

lemma Stores.real_sum {g : ZMod m → ℝ}
    (h : Stores w x a (fun t => (g t:ℂ))) (hw : 2*a+2 ≤ radix w) :
    ∑ t, g t = m*(extract w m x:ℝ) := by
  apply Complex.ofReal_injective
  simpa using h.sum hw

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiBar -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]

def Holds (p : Bar w m) (F : ZMod m → ℂ) := Stores w p.x p.b F

variable {p q : Bar w m}
omit [NeZero w] in
lemma Holds.add (h : Holds p F) (h' : Holds q G) : Holds (p+q) (F+G) := Stores.add h h'

omit [NeZero w] in
lemma Holds.sub (h : Holds p F) (h' : Holds q G) : Holds (p-q) (F-G) := Stores.sub h h'

omit [NeZero w] in
lemma Holds.mul (h : Holds p F) (h' : Holds q G) : Holds (p*q) (F*G) := Stores.mul h h'

lemma holds_num (a : ℕ) :
    Holds (m:=m) (w:=w) (Bar.num a) (a:ZMod m → ℂ) := by
  have ht : 0 < shelf w m := by
    have hp : 1 < 2^(w*m) := Nat.one_lt_two_pow (Nat.mul_ne_zero (NeZero.ne w) (NeZero.ne m))
    rw [←ceiling_add] at hp
    exact Nat.lt_of_succ_lt_succ hp
  refine ⟨(Nat.mod_lt a ht).le,Unit,inferInstance,fun _ => 0,fun _ => a,?_,?_,?_⟩
  · simp [weight,Bar.num]
  · change ((a % shelf w m:ℕ):ZMod (shelf w m)) = _
    simp [pack,digit]
  · funext i
    simp [tune,char]

omit [NeZero w] in
lemma Holds.mean (h : Holds p F) (hc : p.valid) : (𝔼 t, F t) = (p.value:ℂ) :=
  Stores.mean h (Nat.ble_eq.mp hc)

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiOrbit -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
def walk (a : ZMod m) (n : ℕ) (t : ZMod m) :=
  ∑ i ∈ range n, char (2^(i+1)*a) t

omit [NeZero w] [NeZero m] in
lemma dub_eq (a : ℕ) : (dub m a:ZMod m) = 2*(a:ZMod m) := by
  change (( (a+a) % m : ℕ) : ZMod m) = _
  rw [ZMod.natCast_mod,Nat.cast_add,two_mul]

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiPort -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}

def series (v : ℕ) (R : Finset I) (i : I → ℕ) := ∑ j ∈ R, radix v ^ i j

def turn (a : ZMod m) (i : ℕ) := (2^(i+1)*a).val

omit [NeZero m] in
lemma trail_eq (v a n : ℕ) : trail v m n a = series v (range n) (turn (m:=m) a) := by
  induction n generalizing a with
  | zero => simp [trail,series]
  | succ n ih =>
    rw [trail]
    change bead v (dub m a) + _ = _
    rw [ih,bead_eq,series,series,sum_range_succ',add_comm _ (radix v ^ _)]
    unfold turn
    have hd : (2*(a:ZMod m)).val = dub m a := by
      rw [two_mul,←Nat.cast_add,ZMod.val_natCast]
      rfl
    simp only [zero_add,pow_one,hd,dub_eq,←mul_assoc,←pow_succ]

lemma holds_run (n a : ℕ) :
    Holds (w:=w) (orderRun n a) (walk (m:=m) a n) := by
  rw [show orderRun (w:=w) (m:=m) n a = exactRun n a by cases a <;> rfl]
  have ht : 0 < shelf w m := by
    have hp : 1 < 2^(w*m) := Nat.one_lt_two_pow (Nat.mul_ne_zero (NeZero.ne w) (NeZero.ne m))
    rw [←ceiling_add] at hp
    exact Nat.lt_of_succ_lt_succ hp
  refine ⟨(Nat.mod_lt _ ht).le, Fin n,inferInstance,
    fun i => 2^(i.val+1)*(a:ZMod m),fun _ => 1,?_,?_,?_⟩
  · simp [weight,exactRun]
  · change ((trail w m n a % shelf w m:ℕ) : ZMod (shelf w m)) = _
    rw [ZMod.natCast_mod,trail_eq,series,←Fin.sum_univ_eq_sum_range]
    simp only [turn,pack,digit,Nat.cast_sum,Nat.cast_pow,Int.cast_one,one_mul]
  · funext t
    rw [walk,←Fin.sum_univ_eq_sum_range]
    simp only [tune,Int.cast_one,one_mul]

structure Port (w m : ℕ) [NeZero m] where
  born : Bar w m
  tone : ZMod m → ℂ
  ok : Holds born tone

instance : Add (Port w m) := ⟨fun A B => ⟨A.born+B.born,A.tone+B.tone,A.ok.add B.ok⟩⟩
instance : Sub (Port w m) := ⟨fun A B => ⟨A.born-B.born,A.tone-B.tone,A.ok.sub B.ok⟩⟩
instance : Mul (Port w m) := ⟨fun A B => ⟨A.born*B.born,A.tone*B.tone,A.ok.mul B.ok⟩⟩
instance : NatCast (Port w m) := ⟨fun a => ⟨a,a,holds_num a⟩⟩

def packet (h a : ℕ) : Port w m := ⟨orderRun h a,walk a h,holds_run h a⟩

variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiPair -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]

def corr (m h a b : ℕ) : Bar w m :=
  common m h (orderRun h) a b

def exactCorr (m h a b : ℕ) [NeZero m] (t : ZMod m) :=
  common m h (fun v => walk v h t) a b

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiRules -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
structure Law (f : α → β) : Prop where
  add : ∀ a b, f (a+b) = f a + f b
  sub : ∀ a b, f (a-b) = f a - f b
  mul : ∀ a b, f (a*b) = f a * f b
  num : ∀ a : ℕ, f a = (a:β)

def vec (f : α → β) (p : Vec α) : Vec β := (f p.1,f p.2)
def mat (f : α → β) (g : Mat α) : Mat β := (vec f g.1,vec f g.2)

namespace Law
variable {f : α → β} (h : Law f) (P Q : Vec α) (M : Mat α)
include h

lemma ip_eq : f (ip P Q) = ip (vec f P) (vec f Q) := by
  simp only [ip,vec,h.sub,h.mul]
lemma mv_eq : vec f (mv M P) = mv (mat f M) (vec f P) := by
  simp only [mv,vec,mat,h.ip_eq]
lemma vol_eq : f (volume M) = volume (mat f M) := by
  simp only [volume,mat,h.sub,h.ip_eq]
lemma swap_eq : mat f (swap M) = swap (mat f M) := by
  exact (congrArg (fun _ : Law f => mat f (swap M)) (rfl : h = h))
lemma quad_eq (a d e b : α) :
    f (quad a d e b P Q) = quad (f a) (f d) (f e) (f b) (vec f P) (vec f Q) := by
  simp only [quad,scale,h.add,h.mul,h.num,h.ip_eq]
lemma third_eq (a b : α) :
    f (third a b M P Q) = third (f a) (f b) (mat f M) (vec f P) (vec f Q) := by
  simp only [third,scale,h.add,h.mul,h.num,h.ip_eq,h.mv_eq,h.swap_eq]

end Law

end
end Linnik2.Meranti.OrbitFold

end
/- MerantiMap -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
namespace Law
variable {f : α → β} (h : Law f) (P Q : Vec α) (M : Mat α)
include h

lemma raw_eq : f (rawForm P Q M) = rawForm (vec f P) (vec f Q) (mat f M) := by
  simp only [rawForm,scale,h.add,h.mul,h.num,h.ip_eq,h.mv_eq,h.swap_eq,h.vol_eq,
    h.quad_eq,h.third_eq]

lemma soft_eq : f (softForm P Q M) = softForm (vec f P) (vec f Q) (mat f M) := by
  simp only [softForm,scale,h.add,h.mul,h.num,h.ip_eq,h.mv_eq,h.swap_eq,h.vol_eq,
    h.quad_eq,h.third_eq]

lemma build_eq (Y Z : Vec α) (n : ℕ) :
    mat f (build P Q Y Z n) = build (vec f P) (vec f Q) (vec f Y) (vec f Z) n := by
  simp only [build,mat,vec,h.mul,h.num,h.add,h.sub]

lemma times_eq (n : ℕ) : vec f (times n P) = times n (vec f P) := by
  simp only [times,vec,h.mul,h.num]

lemma combine_eq (Y Z U V : Vec α) (n : ℕ) :
    f (combine n P Q Y Z U V) =
      combine n (vec f P) (vec f Q) (vec f Y) (vec f Z) (vec f U) (vec f V) := by
  simp only [combine,form,scale,h.mul,h.num,h.add,h.raw_eq,h.soft_eq,h.build_eq,h.times_eq]

end Law

end
end Linnik2.Meranti.OrbitFold

end

/- MerantiCorr -/
section
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
namespace Law
variable {f : α → β} (h : Law f) (P Q : Vec α) (M : Mat α)
include h

lemma sample_eq (S : ℕ → α) (m a : ℕ) :
    vec f (sample m S a) = sample m (f ∘ S) a := by
  simp only [sample,vec,both,h.sub,h.add,Function.comp_apply]

lemma whisk_eq (X Y Z U V : Vec α) :
    vec f (whisk P Q X Y Z U V) =
    whisk (vec f P) (vec f Q) (vec f X) (vec f Y) (vec f Z) (vec f U) (vec f V) := by
  simp only [whisk,stir,scale,vec,h.add,h.mul,h.num]

lemma common_eq (S : ℕ → α) (m n a b : ℕ) :
    f (common m n S a b) = common m n (f ∘ S) a b := by
  simp only [common,blend,h.combine_eq,h.whisk_eq,h.sample_eq]

end Law

def atPort (t : ZMod m) (v : Port w m) := v.tone t
lemma to_born : Law (Port.born (m:=m) (w:=w)) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma to_tone (t : ZMod m) : Law (atPort (w:=w) t) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma holds_corr (h a b : ℕ) :
    Holds (w:=w) (corr m h a b) (exactCorr m h a b) := by
  have hb : (common m h (packet (w:=w) (m:=m) h) a b).born = corr (w:=w) m h a b :=
    to_born.common_eq _ _ _ _ _
  have ht : (common m h (packet (w:=w) (m:=m) h) a b).tone = exactCorr m h a b := by
    funext t
    exact (to_tone t).common_eq _ _ _ _ _
  rw [←hb,←ht]
  exact Port.ok _

end
end Linnik2.Meranti.OrbitFold

end


namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m r : ℕ}
lemma refl_cast (m b : ℕ) [NeZero m] : (reflAt m b : ZMod m) = -(b:ZMod m) := by
  change ((m-b % m:ℕ) : ZMod m) = _
  rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos m)).le,ZMod.natCast_self,ZMod.natCast_mod,zero_sub]
lemma swapFactor {r : ℕ} (hr : r % 3 ≠ 0) :
    ∃ z : ZMod (3*r), z*z = 1 ∧ z*3 = 3 ∧ z*r = -(r : ZMod (3*r)) := by
  have hd : 3 ∣ 2 + r*r := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod]
    have h : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases h with h|h <;> rw [h]
  let a : ZMod (3*r) := r
  have hm : 3*a = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_self (3*r))
  have he : (2+a*a)*a = 0 := by
    have q := (ZMod.natCast_eq_zero_iff ((2+r*r)*r) (3*r)).mpr (Nat.mul_dvd_mul hd (dvd_refl r))
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using q
  refine ⟨1+a*a,?_,?_,?_⟩
  · rw [show (1+a*a)*(1+a*a) = 1+a*((2+a*a)*a) by ring,he,mul_zero,add_zero]
  · rw [show (1+a*a)*3 = 3+a*(3*a) by ring,hm,mul_zero,add_zero]
  · change (1+a*a)*a = -a
    rw [show (1+a*a)*a = (2+a*a)*a-a by ring,he,zero_sub]

def focus [NeZero m] (h : ℕ) (x : ZMod m) := both (walk x h 1) (walk (-x) h 1)

lemma sample_focus [NeZero m] (h a : ℕ) (s : ZMod m) :
    sample m (fun v => walk v h s) a = focus h ((a:ZMod m)*s) := by
  change both (walk (((a % m:ℕ):ZMod m)) h s) (walk (reflAt m a) h s) = _
  rw [ZMod.natCast_mod,refl_cast]
  simp only [focus,walk,char,mul_one,mul_neg,neg_mul,mul_assoc]

lemma exact_move [NeZero m] (h a b c d : ℕ) (s t : ZMod m)
    (ha : (a:ZMod m)*s = (c:ZMod m)*t) (hb : (b:ZMod m)*s = (d:ZMod m)*t) :
    exactCorr m h a b s = exactCorr m h c d t := by
  simp only [exactCorr,common,blend,sample_focus,Nat.cast_add,Nat.cast_mul,refl_cast,
    right_distrib,neg_mul,mul_assoc,ha,hb]

end
end Linnik2.Meranti.OrbitFold

namespace Linnik2.Meranti
noncomputable section
open Finset
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {D T : Type} [Add T] [Sub T]
variable {w m k r s x y z a b c n : ℕ}

def slotPair (g : D → D → T) (x y z s t u : D) :=
  ((g x s + g x s) - (g x t + g x u)) +
  ((g y t + g y t) - (g y u + g y s)) +
  ((g z u + g z u) - (g z s + g z t))

def sumPair (g : ℕ → ℕ → T) (r a b : ℕ) :=
  slotPair g (3*a) (3*a+r) (3*a+2*r) (3*b) (3*b+r) (3*b+2*r)

def gridPair (w r h a b : ℕ) :=
  sumPair (common (3*r) h (orderRun (w:=w) (m:=3*r) h)) r a b

structure Label where
  modn : ℕ
  fst : ℕ
  snd : ℕ
  coeff : ℤ
  dvd : modn ∣ 35

def key (j : ℕ) := ([
  ⟨1,0,0,206,by decide⟩,
  ⟨5,0,1,-232,by decide⟩,
  ⟨5,1,1,59,by decide⟩,
  ⟨5,1,2,58,by decide⟩,
  ⟨5,1,4,29,by decide⟩,
  ⟨7,0,1,-132,by decide⟩,
  ⟨7,1,1,39,by decide⟩,
  ⟨7,1,2,22,by decide⟩,
  ⟨7,1,3,22,by decide⟩,
  ⟨7,1,6,11,by decide⟩,
  ⟨35,0,1,-48,by decide⟩,
  ⟨35,1,1,11,by decide⟩,
  ⟨35,1,2,-2,by decide⟩,
  ⟨35,1,3,-2,by decide⟩,
  ⟨35,1,4,-2,by decide⟩,
  ⟨35,1,5,8,by decide⟩,
  ⟨35,1,6,4,by decide⟩,
  ⟨35,1,7,12,by decide⟩,
  ⟨35,1,8,12,by decide⟩,
  ⟨35,1,10,8,by decide⟩,
  ⟨35,1,11,8,by decide⟩,
  ⟨35,1,13,-2,by decide⟩,
  ⟨35,1,14,12,by decide⟩,
  ⟨35,1,15,-48,by decide⟩,
  ⟨35,1,17,-2,by decide⟩,
  ⟨35,1,19,-2,by decide⟩,
  ⟨35,1,20,8,by decide⟩,
  ⟨35,1,21,-48,by decide⟩,
  ⟨35,1,23,-2,by decide⟩,
  ⟨35,1,25,8,by decide⟩,
  ⟨35,1,26,8,by decide⟩,
  ⟨35,1,28,12,by decide⟩,
  ⟨35,1,29,6,by decide⟩,
  ⟨35,1,30,8,by decide⟩,
  ⟨35,1,34,-1,by decide⟩,
  ⟨35,5,7,-48,by decide⟩
  ] : List Label).getD j ⟨1,0,0,0,by decide⟩

def mask (x y z : ℕ) : ℤ :=
  if ¬z.Coprime 35 ∧ (z+x).Coprime 35 ∧ (z+y).Coprime 35 then 1 else 0

def bit (e : Label) (x y : ℕ) : ℤ :=
  if e.fst*x % e.modn = e.snd*y % e.modn then 1 else 0

def recipe (x y i : ℕ) : ℤ := (key i).coeff * (bit (key i) x y + bit (key i) y x)

def testKey (x y : ℕ) : Bool :=
  decide (((List.range 36).map (recipe x y)).sum = 70*((List.range 35).map (mask x y)).sum)

theorem hand : (List.range 35).all (fun x => (List.range 35).all (testKey x)) = true := by
  decide +kernel

open Butternut.Myrtle (stride)
structure Aligned (m h : ℕ) : Prop where
  prime : m.Prime
  away : Nat.Coprime 35 m
  good : GBLin.AliasPack.good (35*m) = true
  third : Nat.Coprime 3 (35*m)
  period : stride (35*m) = h

def bits (h : ℕ) := Nat.log2 (h^8)+73

def margin (h : ℕ) (e : Label) := gridPair (bits h) e.modn h e.fst e.snd
def joinedRate (m h : ℕ) (e : Label) :=
  gridPair (bits h) (e.modn*m) h (e.fst*m+e.modn) (e.snd*m+e.modn)
def sound (m h : ℕ) (e : Label) := (joinedRate m h e).valid && (margin h e).valid
def units (m h : ℕ) (e : Label) :=
  e.coeff * ((m:ℤ)*(joinedRate m h e).value - (margin h e).value)

def Interval (m h i j : ℕ) (v : ℤ) : Prop :=
  ∀ F : Label → ℝ, (∀ e, sound m h e → F e = 3*(units m h e:ℝ)) →
    (∑ t ∈ range j, F (key (i+t))) = 3*(v:ℝ)

lemma ticket (m h i : ℕ) (v : ℤ)
    (hv : (sound m h (key i) && (units m h (key i) == v)) = true) :
    Interval m h i 1 v := by
  obtain ⟨hs,he⟩ := (Bool.and_eq_true _ _).mp hv
  intro F hf
  rw [sum_range_one,add_zero,hf _ hs,beq_iff_eq.mp he]

theorem period11 : Aligned 11 60 := by
  constructor <;> decide +kernel

theorem period13 : Aligned 13 12 := by
  constructor <;> decide +kernel

theorem period17 : Aligned 17 24 := by
  constructor <;> decide +kernel

theorem period19 : Aligned 19 36 := by
  constructor <;> decide +kernel

theorem period31 : Aligned 31 60 := by
  constructor <;> decide +kernel

theorem period43 : Aligned 43 84 := by
  constructor <;> decide +kernel

theorem period73 : Aligned 73 36 := by
  constructor <;> decide +kernel

theorem period127 : Aligned 127 84 := by
  constructor <;> decide +kernel

end
end Linnik2.Meranti

namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical
noncomputable section

variable {r h w : ℕ}

def shorter {T : Type} [Add T] [Sub T] (g : ℕ → ℕ → T) (r a b : ℕ) :=
  let x := 3*a
  let y := 3*a+r
  let s := 3*b
  let t := 3*b+r
  let u := 3*b+2*r
  ((g x s + g x s) - (g x t + g x t)) +
  ((g y t + g y t) - (g y u + g y s)) +
  ((g y t + g y t) - (g y s + g y u))

def readPair (r h a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  sumPair (fun c d => exactCorr (3*r) h c d t) r a b

def readShorter (r h a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  shorter (fun c d => exactCorr (3*r) h c d t) r a b

lemma grid_hold [NeZero r] [NeZero w] (h a b : ℕ) :
    Holds (gridPair w r h a b) (readPair r h a b) := by
  have ho := holds_corr (m:=3*r) (w:=w) h
  exact (((ho _ _).add (ho _ _)).sub ((ho _ _).add (ho _ _)) |>.add
    (((ho _ _).add (ho _ _)).sub ((ho _ _).add (ho _ _)))).add
    (((ho _ _).add (ho _ _)).sub ((ho _ _).add (ho _ _)))

lemma exchange [NeZero r] (hr : r % 3 ≠ 0) :
    ∃ τ : Equiv.Perm (ZMod (3*r)),
      (∀ (a : ℕ) t, ((3*a : ℕ):ZMod (3*r))*τ t = ((3*a:ℕ):ZMod (3*r))*t) ∧
      (∀ (a : ℕ) t, ((3*a+r:ℕ):ZMod (3*r))*τ t = ((3*a+2*r:ℕ):ZMod (3*r))*t) ∧
      (∀ (a : ℕ) t, ((3*a+2*r:ℕ):ZMod (3*r))*τ t = ((3*a+r:ℕ):ZMod (3*r))*t) := by
  obtain ⟨z,hz,h3,h1⟩ := swapFactor hr
  have hf : Function.Involutive (fun t => z*t) := by
    intro t
    change z*(z*t) = t
    rw [←mul_assoc,hz,one_mul]
  have hm : 3*(r : ZMod (3*r)) = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_self (3*r))
  have h2 : -(r : ZMod (3*r)) = 2*r := by
    rw [show 2*(r : ZMod (3*r)) = 3*r-r by ring,hm,zero_sub]
  have hs (a : ℕ) t : ((3*a+r:ℕ):ZMod (3*r))*(z*t) = ((3*a+2*r:ℕ):ZMod (3*r))*t := by
    push_cast
    rw [mul_left_comm,←mul_assoc,mul_add,←mul_assoc,h3,h1,h2]
  refine ⟨hf.toPerm _,?_,hs,?_⟩
  · intro a t
    change ((3*a:ℕ):ZMod (3*r))*(z*t) = _
    push_cast
    rw [mul_left_comm,←mul_assoc,←mul_assoc,h3]
  · intro a t
    change ((3*a+2*r:ℕ):ZMod (3*r))*(z*t) = _
    rw [←hs,←mul_assoc z,hz,one_mul]

lemma read_equiv [NeZero r] (hr : r % 3 ≠ 0) (h a b : ℕ) :
    (𝔼 t, readPair r h a b t) = 𝔼 t, readShorter r h a b t := by
  obtain ⟨τ,h0,h1,h2⟩ := exchange hr
  have eq {i j i' j' : ℕ}
      (hi : ∀ t, (i:ZMod (3*r))*τ t = (i':ZMod (3*r))*t)
      (hj : ∀ t, (j:ZMod (3*r))*τ t = (j':ZMod (3*r))*t) :
      (𝔼 t, exactCorr (3*r) h i' j' t) = 𝔼 t, exactCorr (3*r) h i j t :=
    Fintype.expect_equiv τ _ _ fun t =>
      (exact_move _ _ _ _ _ _ _ (hi t) (hj t)).symm
  simp only [readPair,readShorter,sumPair,slotPair,shorter,expect_add_distrib,expect_sub_distrib]
  rw [eq (h0 a) (h1 b),eq (h1 a) (h1 b),eq (h1 a) (h0 b),eq (h1 a) (h2 b)]


end
end Linnik2.Meranti.OrbitFold

namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical
noncomputable section
variable {r m w h : ℕ}

def down (hc : Nat.Coprime 3 r) : ZMod (3*r) →+* ZMod r :=
  (RingHom.snd (ZMod 3) (ZMod r)).comp (ZMod.chineseRemainder hc).toRingHom

lemma down_char [NeZero r] (hc : Nat.Coprime 3 r) (x : ZMod (3*r)) :
    ZMod.stdAddChar (3*x) = ZMod.stdAddChar (down hc x) := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, show 3*(n : ZMod (3*r)) = ((3*n:ℤ):ZMod (3*r)) by push_cast; rfl,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hne : (r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  field_simp

lemma down_focus [NeZero r] (hc : Nat.Coprime 3 r) (h : ℕ) (x : ZMod (3*r)) :
    focus h (3*x) = focus h (down hc x) := by
  have H (y : ZMod (3*r)) : walk (3*y) h 1 = walk (down hc y) h 1 := by
    refine sum_congr rfl fun i _ => ?_
    rw [char,char,mul_one,mul_one,mul_left_comm,down_char hc,map_mul,map_pow,map_ofNat]
  rw [focus,focus,←mul_neg,H,H,map_neg]

def slope [NeZero m] (h : ℕ) (x y : ZMod m) :=
  whisk (focus h (x+y)) (focus h (x+2*y)) (focus h (2*x+y))
    (focus h (x+4*y)) (focus h (4*x+y)) (focus h (x+8*y)) (focus h (8*x+y))

def term [NeZero m] (h : ℕ) (x y : ZMod m) :=
  combine h (focus h x) (focus h y) (focus h (x+y)) (focus h (x + -y))
    (slope h x y) (slope h x (-y))

lemma corr_term [NeZero m] (h a b : ℕ) (s : ZMod m) :
    exactCorr m h a b s = term h ((a:ZMod m)*s) ((b:ZMod m)*s) := by
  simp only [term,slope,exactCorr,common,blend,sample_focus,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,refl_cast,add_mul,neg_mul,mul_assoc]

lemma down_slope [NeZero r] (hc : Nat.Coprime 3 r) (h : ℕ) (x y : ZMod (3*r)) :
    slope h (3*x) (3*y) = slope h (down hc x) (down hc y) := by
  simp only [slope,mul_left_comm (2:ZMod (3*r)) 3,mul_left_comm (4:ZMod (3*r)) 3,
    mul_left_comm (8:ZMod (3*r)) 3,←mul_add,down_focus hc,map_add,map_mul,map_ofNat]

lemma down_term [NeZero r] (hc : Nat.Coprime 3 r) (h : ℕ) (x y : ZMod (3*r)) :
    term h (3*x) (3*y) = term h (down hc x) (down hc y) := by
  simp only [term,←mul_neg,←mul_add,down_focus hc,down_slope hc,map_add,map_neg]

lemma down_corr [NeZero r] (hc : Nat.Coprime 3 r) (h a b : ℕ) :
    (𝔼 t, exactCorr (3*r) h (3*a) (3*b) t) = 𝔼 t, exactCorr r h a b t := by
  have point (t : ZMod (3*r)) :
      exactCorr (3*r) h (3*a) (3*b) t = exactCorr r h a b (down hc t) := by
    rw [corr_term,corr_term,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      mul_assoc,mul_assoc 3,down_term hc,map_mul,map_mul,map_natCast,map_natCast]
  have H := Fintype.expect_equiv (ZMod.chineseRemainder hc).toEquiv
    (fun t => exactCorr (3*r) h (3*a) (3*b) t)
    (fun z => exactCorr r h a b z.2) point
  rw [←univ_product_univ,expect_product] at H
  exact H.trans (expect_const univ_nonempty _)

end
end Linnik2.Meranti.OrbitFold
namespace Linnik2.Meranti.OrbitFold
open Finset
open scoped BigOperators Classical
noncomputable section
variable {r w h : ℕ}

def rest {T : Type} [Add T] [Sub T] (g : ℕ → ℕ → T) (r a b : ℕ) :=
  let x := 3*a
  let y := 3*a+r
  let s := 3*b
  let t := 3*b+r
  let u := 3*b+2*r
  ((g y t + g y t) - (g y u + g y s)) - g x t

def tailGrid (w r h a b : ℕ) := rest (corr (w:=w) (3*r) h) r a b
def readTail (r h a b : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  rest (fun c d => exactCorr (3*r) h c d t) r a b
def fastValue (w r h a b : ℕ) :=
  2*((corr (w:=w) r h a b).value + (tailGrid w r h a b).value)
def checked (w r h a b : ℕ) :=
  (corr (w:=w) r h a b).valid && (tailGrid w r h a b).valid

lemma tail_hold [NeZero r] [NeZero w] (h a b : ℕ) :
    Holds (tailGrid w r h a b) (readTail r h a b) := by
  have ho := holds_corr (m:=3*r) (w:=w) h
  exact (((ho _ _).add (ho _ _)).sub ((ho _ _).add (ho _ _))).sub (ho _ _)

lemma packed_eq (hr : r % 3 ≠ 0) (hw : 0 < w) {a b : ℕ}
    (hv : (gridPair w r h a b).valid) (hf : checked w r h a b) :
    (gridPair w r h a b).value = fastValue w r h a b := by
  let : NeZero r := ⟨by omega⟩
  let : NeZero w := ⟨hw.ne'⟩
  have hc : Nat.Coprime 3 r := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun hd => hr (Nat.mod_eq_zero_of_dvd hd))
  obtain ⟨hx,hy⟩ := (Bool.and_eq_true _ _).mp hf
  apply Int.cast_injective (α:=ℂ)
  rw [←(grid_hold h a b).mean hv,read_equiv hr,fastValue,Int.cast_mul,Int.cast_add,
    Int.cast_ofNat,←(holds_corr h a b).mean hx,←(tail_hold h a b).mean hy]
  simp only [readShorter,shorter,readTail,rest,expect_add_distrib,expect_sub_distrib]
  rw [down_corr hc]
  ring


end
end Linnik2.Meranti.OrbitFold

namespace Linnik2.Meranti.OrbitFold
open Finset
noncomputable section
variable {w m r h : ℕ}

lemma snap_eq {U : Type} (a : ℕ) (f : ℕ → U) : snap a f = f a := by cases a <;> rfl

def spine (w m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f a => snap (dub m a) (fun b => Nat.add (bead w b) (f b)))

lemma spine_eq (w m h a : ℕ) : spine w m h a = trail w m h a := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    change snap (dub m a) (fun b => Nat.add (bead w b) (spine w m h b)) = _
    rw [snap_eq]
    simp only [ih,trail]

def evalRun (w m h a : ℕ) : Bar w m :=
  snap a (fun t => ⟨Nat.mod (spine w m h t) (shelf w m),h⟩)

lemma eval_eq (w m h : ℕ) : evalRun w m h = orderRun h := by
  funext a
  rw [evalRun,orderRun,snap_eq,snap_eq]
  simp only [spine_eq,exactRun]


lemma add_b (a b : Bar w m) : (a+b).b = a.b+b.b := rfl
lemma sub_b (a b : Bar w m) : (a-b).b = a.b+b.b := rfl
lemma mul_b (a b : Bar w m) : (a*b).b = a.b*b.b := rfl
lemma num_b (a : ℕ) : (a : Bar w m).b = a := rfl
lemma step_b (h a : ℕ) : (orderRun (w:=w) (m:=m) h a).b = h := by
  rw [orderRun,snap_eq]
  rfl

def cap (h : ℕ) := 35175782154240000000*h^8
set_option maxHeartbeats 5000000 in
lemma common_b (h a b : ℕ) :
    (common m h (orderRun (w:=w) (m:=m) h) a b).b = cap h := by
  simp only [common,combine,form,rawForm,softForm,quad,third,scale,ip,mv,swap,
    volume,build,times,blend,whisk,stir,sample,both,add_b,sub_b,mul_b,num_b,step_b,cap]
  ring

lemma fitting (h : ℕ) (p : Bar w m)
    (hw : Nat.log2 (h^8)+71 ≤ w) (hb : p.b ≤ 12*cap h) : p.valid := by
  rw [Bar.valid,Nat.ble_eq,radix_eq]
  have h1 : h^8 < 2^(Nat.log2 (h^8)+1) := Nat.lt_log2_self
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  rw [show Nat.log2 (h^8)+71 = (Nat.log2 (h^8)+1)+70 by omega,pow_add]
  change 2*p.b+2 ≤ _
  unfold cap at hb
  norm_num
  omega



lemma grid_b (r h a b : ℕ) : (gridPair (bits h) r h a b).valid := by
  refine fitting h _ (by unfold bits; omega) ?_
  simp only [gridPair,sumPair,slotPair,add_b,sub_b,common_b]
  omega

lemma checked_ok (r h a b : ℕ) : checked (bits h) r h a b := by
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · refine fitting h _ (by unfold bits; omega) ?_
    simp only [corr,common_b]
    omega
  · refine fitting h _ (by unfold bits; omega) ?_
    simp only [tailGrid,rest,corr,add_b,sub_b,common_b]
    omega

def rapid (w m h : ℕ) := common m h (evalRun w m h)

lemma rapid_eq (w m h : ℕ) : rapid w m h = corr (w:=w) m h := by
  rw [rapid,eval_eq]
  rfl

def evaluate (r h a b : ℕ) :=
  2*((rapid (bits h) r h a b).value + (rest (rapid (bits h) (3*r) h) r a b).value)

lemma evaluate_eq (hr : r % 3 ≠ 0) (h a b : ℕ) :
    (gridPair (bits h) r h a b).value = evaluate r h a b := by
  rw [packed_eq hr (by unfold bits; omega) (grid_b r h a b) (checked_ok r h a b)]
  simp only [evaluate,rapid_eq,fastValue,tailGrid]

def freshCheck (m h : ℕ) (e : Label) (v : ℤ) :=
  decide ((e.modn*m) % 3 ≠ 0 ∧ e.modn % 3 ≠ 0) &&
    (e.coeff * ((m:ℤ)*evaluate (e.modn*m) h (e.fst*m+e.modn) (e.snd*m+e.modn) -
      evaluate e.modn h e.fst e.snd) == v)

lemma quick_ok (m h : ℕ) (e : Label) (v : ℤ)
    (hv : freshCheck m h e v) : (sound m h e && (units m h e == v)) = true := by
  simp only [freshCheck,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨h1,h2⟩,he⟩ := hv
  refine (Bool.and_eq_true _ _).mpr ⟨?_,?_⟩
  · exact (Bool.and_eq_true _ _).mpr ⟨grid_b _ _ _ _,grid_b _ _ _ _⟩
  unfold units joinedRate margin
  rw [evaluate_eq h1,evaluate_eq h2]
  exact he

lemma fastTicket (m h i : ℕ) (v : ℤ) (hv : freshCheck m h (key i) v) :
    Interval m h i 1 v := ticket m h i v (quick_ok _ _ _ _ hv)

end
end Linnik2.Meranti.OrbitFold

namespace Linnik2.Meranti
noncomputable section
open OrbitFold

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem rowsVerified :
(((((((((Interval 11 60 0 1 (515789424901299740426108928000000)) ∧
(Interval 11 60 1 1 (-85120143951179867605696512000000))) ∧
((Interval 11 60 2 1 (49044250735130413799099596800000)) ∧
(Interval 11 60 3 1 (28654576213667196711311769600000)))) ∧
(((Interval 11 60 4 1 (12868034627996532306188697600000)) ∧
(Interval 11 60 5 1 (-61204786126367822488535040000000))) ∧
((Interval 11 60 6 1 (20535136239308994659745792000000)) ∧
((Interval 11 60 7 1 (7968790399287655387260518400000)) ∧
(Interval 11 60 8 1 (8344400247392215531467571200000)))))) ∧
((((Interval 11 60 9 1 (4027116201715034080306790400000)) ∧
(Interval 11 60 10 1 (-3261308197363213318225920000000))) ∧
((Interval 11 60 11 1 (2132104607677251965524377600000)) ∧
(Interval 11 60 12 1 (-142405675573458456281088000000)))) ∧
(((Interval 11 60 13 1 (-149642534779801139832422400000)) ∧
(Interval 11 60 14 1 (-128199851157002239239782400000))) ∧
((Interval 11 60 15 1 (445114365238370233221120000000)) ∧
((Interval 11 60 16 1 (478985296217719721007513600000)) ∧
(Interval 11 60 17 1 (1097876483282268073230336000000))))))) ∧
(((((Interval 11 60 18 1 (1248712240358724759296409600000)) ∧
(Interval 11 60 19 1 (445040546721453712185753600000))) ∧
((Interval 11 60 20 1 (951866694599071689709977600000)) ∧
(Interval 11 60 21 1 (-144000498494625174414950400000)))) ∧
(((Interval 11 60 22 1 (986056293333067609669632000000)) ∧
(Interval 11 60 23 1 (-3723781454691122766938112000000))) ∧
((Interval 11 60 24 1 (-149695149619327255393075200000)) ∧
((Interval 11 60 25 1 (-134536386798161978720256000000)) ∧
(Interval 11 60 26 1 (428961288590810780427878400000)))))) ∧
((((Interval 11 60 27 1 (-7388964329209855186305024000000)) ∧
(Interval 11 60 28 1 (-142640204370677186376499200000))) ∧
((Interval 11 60 29 1 (423881798333614957736755200000)) ∧
(Interval 11 60 30 1 (1020131552411503478754508800000)))) ∧
(((Interval 11 60 31 1 (1097876483282268073230336000000)) ∧
(Interval 11 60 32 1 (562503278369945822743756800000))) ∧
((Interval 11 60 33 1 (423935628394245373978214400000)) ∧
((Interval 11 60 34 1 (-64439019984849328668672000000)) ∧
(Interval 11 60 35 1 (-3261308197363213318225920000000)))))))) ∧
((((((Interval 13 12 0 1 (911431720961258123427840000)) ∧
(Interval 13 12 1 1 (-41922632264468570717552640))) ∧
((Interval 13 12 2 1 (517456003391942024264417280)) ∧
(Interval 13 12 3 1 (-1821544428920254633082880)))) ∧
(((Interval 13 12 4 1 (17223185317114565980323840)) ∧
(Interval 13 12 5 1 (-169149667261011990172139520))) ∧
((Interval 13 12 6 1 (423796076514500454006128640)) ∧
((Interval 13 12 7 1 (31687966947073439846891520)) ∧
(Interval 13 12 8 1 (25818057238872208284057600)))))) ∧
((((Interval 13 12 9 1 (13191991671656956758589440)) ∧
(Interval 13 12 10 1 (-3173453420578810751877120))) ∧
((Interval 13 12 11 1 (164176699756430602964828160)) ∧
(Interval 13 12 12 1 (118189733521474914877440)))) ∧
(((Interval 13 12 13 1 (-37316060315035883274240)) ∧
(Interval 13 12 14 1 (-566214871007656673280))) ∧
((Interval 13 12 15 1 (-208897161789854145576960)) ∧
((Interval 13 12 16 1 (9964050784836649211658240)) ∧
(Interval 13 12 17 1 (-492987477028387789209600))))))) ∧
(((((Interval 13 12 18 1 (8584937459186082345123840)) ∧
(Interval 13 12 19 1 (-169903723548430313717760))) ∧
((Interval 13 12 20 1 (19428850118646208565084160)) ∧
(Interval 13 12 21 1 (357188999223697546936320)))) ∧
(((Interval 13 12 22 1 (863209408195710009999360)) ∧
(Interval 13 12 23 1 (-55431786976084147600097280))) ∧
((Interval 13 12 24 1 (59379707638483444039680)) ∧
((Interval 13 12 25 1 (85574123954900670873600)) ∧
(Interval 13 12 26 1 (48137014266495919718400)))))) ∧
((((Interval 13 12 27 1 (-97902621539668208658677760)) ∧
(Interval 13 12 28 1 (356893660760428353945600))) ∧
((Interval 13 12 29 1 (206835158700556906659840)) ∧
(Interval 13 12 30 1 (17756962944846594236743680)))) ∧
(((Interval 13 12 31 1 (-741464106688819463454720)) ∧
(Interval 13 12 32 1 (5268142815749010924503040))) ∧
((Interval 13 12 33 1 (-178591364001142438625280)) ∧
((Interval 13 12 34 1 (-61958335805857883750400)) ∧
(Interval 13 12 35 1 (8835335772773954208399360))))))))) ∧
(((((((Interval 17 24 0 1 (782118507213159703468761415680)) ∧
(Interval 17 24 1 1 (-50576734126752255147748884480))) ∧
((Interval 17 24 2 1 (519349633866812266704776724480)) ∧
(Interval 17 24 3 1 (-16727392530408920030222745600)))) ∧
(((Interval 17 24 4 1 (8765913123258306412853329920)) ∧
(Interval 17 24 5 1 (-92808021352154873119270502400))) ∧
((Interval 17 24 6 1 (34664365976788395421492838400)) ∧
((Interval 17 24 7 1 (12034289852719977683421757440)) ∧
(Interval 17 24 8 1 (12894209107666947489618984960)))))) ∧
((((Interval 17 24 9 1 (5946795517065430866686115840)) ∧
(Interval 17 24 10 1 (-1937805905239550005660876800))) ∧
((Interval 17 24 11 1 (19354746251869408143542845440)) ∧
(Interval 17 24 12 1 (91187602631329846772367360)))) ∧
(((Interval 17 24 13 1 (79825190824319553959362560)) ∧
(Interval 17 24 14 1 (-73292197426395912874229760))) ∧
((Interval 17 24 15 1 (278635126481851320348180480)) ∧
((Interval 17 24 16 1 (5250315552448270594820014080)) ∧
(Interval 17 24 17 1 (-640896265532908813418496000))))))) ∧
(((((Interval 17 24 18 1 (-123397907707571529811230720)) ∧
(Interval 17 24 19 1 (281003274009004808066826240))) ∧
((Interval 17 24 20 1 (10306191999756488476616294400)) ∧
(Interval 17 24 21 1 (105139684894590354692505600)))) ∧
(((Interval 17 24 22 1 (671717480709448767268454400)) ∧
(Interval 17 24 23 1 (-3451466252844608171142021120))) ∧
((Interval 17 24 24 1 (80144038582061884873113600)) ∧
((Interval 17 24 25 1 (-87042161654134269699686400)) ∧
(Interval 17 24 26 1 (158806050709682032937533440)))))) ∧
((((Interval 17 24 27 1 (-78244765930969833025201766400)) ∧
(Interval 17 24 28 1 (90344759015720738158018560))) ∧
((Interval 17 24 29 1 (218483479627986717596712960)) ∧
(Interval 17 24 30 1 (10669332903487155098049576960)))) ∧
(((Interval 17 24 31 1 (-640896265532908813418496000)) ∧
(Interval 17 24 32 1 (406302035670120781578240000))) ∧
((Interval 17 24 33 1 (214140167144279955776471040)) ∧
((Interval 17 24 34 1 (-34245736053823589276712960)) ∧
(Interval 17 24 35 1 (-1937805905239550005660876800)))))))) ∧
((((((Interval 19 36 0 1 (5123893695591111454705582080000)) ∧
(Interval 19 36 1 1 (-846071050323816829692149760000))) ∧
((Interval 19 36 2 1 (535522487507353737740943360000)) ∧
(Interval 19 36 3 1 (284299352799121256994570240000)))) ∧
(((Interval 19 36 4 1 (128284119583853781901639680000)) ∧
(Interval 19 36 5 1 (-776986403308969231889989632000))) ∧
((Interval 19 36 6 1 (2178710452237156100987682816000)) ∧
((Interval 19 36 7 1 (214785452787835693131764858880)) ∧
(Interval 19 36 8 1 (175871880391162812463589621760)))))) ∧
((((Interval 19 36 9 1 (135009249686361608161119436800)) ∧
(Interval 19 36 10 1 (-41262719502985842731652218880))) ∧
((Interval 19 36 11 1 (215885879304488538411085332480)) ∧
(Interval 19 36 12 1 (-3859871426135387965646438400)))) ∧
(((Interval 19 36 13 1 (-3033339190447643949048791040)) ∧
(Interval 19 36 14 1 (-3242866224784897257127280640))) ∧
((Interval 19 36 15 1 (9279423804393155702292480000)) ∧
((Interval 19 36 16 1 (15587394774682881214371594240)) ∧
(Interval 19 36 17 1 (13757916601337945774169784320))))))) ∧
(((((Interval 19 36 18 1 (131643310228449680530656460800)) ∧
(Interval 19 36 19 1 (9203581394538378160106373120))) ∧
((Interval 19 36 20 1 (25442301235954324332431278080)) ∧
(Interval 19 36 21 1 (-4782955705085121275646443520)))) ∧
(((Interval 19 36 22 1 (12390635919999630845946101760)) ∧
(Interval 19 36 23 1 (-394839309827952670936431329280))) ∧
((Interval 19 36 24 1 (-3099397453181183839206113280)) ∧
((Interval 19 36 25 1 (-2794588021378074663714816000)) ∧
(Interval 19 36 26 1 (14091832329091250315172249600)))))) ∧
((((Interval 19 36 27 1 (-99428024250985984525514833920)) ∧
(Interval 19 36 28 1 (-3793532148240454899927613440))) ∧
((Interval 19 36 29 1 (11432573746541401234955304960)) ∧
(Interval 19 36 30 1 (21636866038677190020106813440)))) ∧
(((Interval 19 36 31 1 (13341355470036364895012782080)) ∧
(Interval 19 36 32 1 (60362295719378247461162188800))) ∧
((Interval 19 36 33 1 (11441957925413376896438108160)) ∧
((Interval 19 36 34 1 (-2117795286794111538450923520)) ∧
(Interval 19 36 35 1 (-41163478231606545117201039360)))))))))) ∧
((((((((Interval 31 60 0 1 (2835273108082562966237478912000000)) ∧
(Interval 31 60 1 1 (-475610598800521901643084595200000))) ∧
((Interval 31 60 2 1 (278988267331827679540543488000000)) ∧
(Interval 31 60 3 1 (156197060864583124453215436800000)))) ∧
(((Interval 31 60 4 1 (72112199490535480849229414400000)) ∧
(Interval 31 60 5 1 (-336440174637628830945116160000000))) ∧
((Interval 31 60 6 1 (118107830541964559477479833600000)) ∧
((Interval 31 60 7 1 (44780421829109240364112281600000)) ∧
(Interval 31 60 8 1 (46988292340366138905565593600000)))))) ∧
((((Interval 31 60 9 1 (22775274039003585875804160000000)) ∧
(Interval 31 60 10 1 (-18222628306533406193221632000000))) ∧
((Interval 31 60 11 1 (12027469212493201398929817600000)) ∧
(Interval 31 60 12 1 (-794259918983222655241420800000)))) ∧
(((Interval 31 60 13 1 (-835809611906841811668172800000)) ∧
(Interval 31 60 14 1 (-736550260420030388187955200000))) ∧
((Interval 31 60 15 1 (2545056237675284128176537600000)) ∧
((Interval 31 60 16 1 (2780595978043350248010547200000)) ∧
(Interval 31 60 17 1 (5984561718949544998207488000000))))))) ∧
(((((Interval 31 60 18 1 (7125836330859403329876787200000)) ∧
(Interval 31 60 19 1 (2545056237675284128176537600000))) ∧
((Interval 31 60 20 1 (5513328067455472764557721600000)) ∧
(Interval 31 60 21 1 (-810592438584181108978483200000)))) ∧
(((Interval 31 60 22 1 (5525839041420343360094208000000)) ∧
(Interval 31 60 23 1 (-21592881849770549361141350400000))) ∧
((Interval 31 60 24 1 (-837935229007793147609088000000)) ∧
((Interval 31 60 25 1 (-770526913949911632524083200000)) ∧
(Interval 31 60 26 1 (2474127000749038205140992000000)))))) ∧
((((Interval 31 60 27 1 (-42032130671461797294243840000000)) ∧
(Interval 31 60 28 1 (-794744199890657546128588800000))) ∧
((Interval 31 60 29 1 (2424214682892094766107852800000)) ∧
(Interval 31 60 30 1 (5872864322110078607110963200000)))) ∧
(((Interval 31 60 31 1 (5984561718949544998207488000000)) ∧
(Interval 31 60 32 1 (3289269676916031169757184000000))) ∧
((Interval 31 60 33 1 (2424214682892094766107852800000)) ∧
((Interval 31 60 34 1 (-373866601609639960510464000000)) ∧
(Interval 31 60 35 1 (-18222628306533406193221632000000)))))))) ∧
((((((Interval 43 84 0 1 (57743029258018598819761658831831040)) ∧
(Interval 43 84 1 1 (-9596353878694280920581379750625280))) ∧
((Interval 43 84 2 1 (4957159850792892936857232636641280)) ∧
(Interval 43 84 3 1 (3234431185919660037039297291878400)))) ∧
(((Interval 43 84 4 1 (1434129421151731751118582432399360)) ∧
(Interval 43 84 5 1 (-6851923644425076451104403960627200))) ∧
((Interval 43 84 6 1 (2082625459375832836023415681843200)) ∧
((Interval 43 84 7 1 (896396604842828438257836931153920)) ∧
(Interval 43 84 8 1 (924503935235076583787006357667840)))))) ∧
((((Interval 43 84 9 1 (456440648312628772608489711206400)) ∧
(Interval 43 84 10 1 (-367676393819704249830704205004800))) ∧
((Interval 43 84 11 1 (193631790174037356982925273333760)) ∧
(Interval 43 84 12 1 (-16146668010716759363319748362240)))) ∧
(((Interval 43 84 13 1 (-16698566250698789983112449228800)) ∧
(Interval 43 84 14 1 (-14364316605791623671147072061440))) ∧
((Interval 43 84 15 1 (49652508959614760218238889492480)) ∧
((Interval 43 84 16 1 (49072092198700472715546061701120)) ∧
(Interval 43 84 17 1 (123924566510331802185413689344000))))))) ∧
(((((Interval 43 84 18 1 (127110011421042729041553040343040)) ∧
(Interval 43 84 19 1 (49647561162682209466577049354240))) ∧
((Interval 43 84 20 1 (97068315585282470207218494996480)) ∧
(Interval 43 84 21 1 (-16472625375985391506266060226560)))) ∧
(((Interval 43 84 22 1 (109894974800898984760044630835200)) ∧
(Interval 43 84 23 1 (-378816759571625403951406299217920))) ∧
((Interval 43 84 24 1 (-16740093523259902805665225113600)) ∧
((Interval 43 84 25 1 (-14839620913279531306483407912960)) ∧
(Interval 43 84 26 1 (49157507755573317361391810641920)))))) ∧
((((Interval 43 84 27 1 (-746841408782356751315590604390400)) ∧
(Interval 43 84 28 1 (-16179566207953483703660461424640))) ∧
((Interval 43 84 29 1 (48070925089402660969865533194240)) ∧
(Interval 43 84 30 1 (101933836382795215312561530470400)))) ∧
(((Interval 43 84 31 1 (123924566510331802185413689344000)) ∧
(Interval 43 84 32 1 (56976020281522681395058279710720))) ∧
((Interval 43 84 33 1 (48073127193631481484266050682880)) ∧
((Interval 43 84 34 1 (-7245723402986833958088348794880)) ∧
(Interval 43 84 35 1 (-367676393819704249830704205004800))))))))) ∧
(((((((Interval 73 36 0 1 (35742349835808202466610999459840)) ∧
(Interval 73 36 1 1 (-5950477028520278088701926440960))) ∧
((Interval 73 36 2 1 (3805889484728015538501011374080)) ∧
(Interval 73 36 3 1 (1970259120151223997441245184000)))) ∧
(((Interval 73 36 4 1 (919751405717359114856945418240)) ∧
(Interval 73 36 5 1 (-6830946802155190222489638666240))) ∧
((Interval 73 36 6 1 (13372765432638390881421298237440)) ∧
((Interval 73 36 7 1 (1295575248194951419152952197120)) ∧
(Interval 73 36 8 1 (1175151922981982679665171496960)))))) ∧
((((Interval 73 36 9 1 (622747759002187469447925596160)) ∧
(Interval 73 36 10 1 (-372120043280482183827821690880))) ∧
((Interval 73 36 11 1 (1242844247612649321269632696320)) ∧
(Interval 73 36 12 1 (-23356323046329772102731694080)))) ∧
(((Interval 73 36 13 1 (-20905002957746585648863641600)) ∧
(Interval 73 36 14 1 (-20444349116933090694376980480))) ∧
((Interval 73 36 15 1 (64201648105229739046773719040)) ∧
((Interval 73 36 16 1 (75570199649628586805412495360)) ∧
(Interval 73 36 17 1 (121916500853702094243779051520))))))) ∧
(((((Interval 73 36 18 1 (813263928921101193233395875840)) ∧
(Interval 73 36 19 1 (64201648105229739046773719040))) ∧
((Interval 73 36 20 1 (154444078626854046030951874560)) ∧
(Interval 73 36 21 1 (-22259358165074741798035783680)))) ∧
(((Interval 73 36 22 1 (109571635160473830371308339200)) ∧
(Interval 73 36 23 1 (-2437419257353733168802299904000))) ∧
((Interval 73 36 24 1 (-21051128135736060148375879680)) ∧
((Interval 73 36 25 1 (-18598376324709935624780513280)) ∧
(Interval 73 36 26 1 (67529583246591733079652433920)))))) ∧
((((Interval 73 36 27 1 (-829285355265860485450385326080)) ∧
(Interval 73 36 28 1 (-23290068911618030838963240960))) ∧
((Interval 73 36 29 1 (70335249494428776833294008320)) ∧
(Interval 73 36 30 1 (144114736751990433350858833920)))) ∧
(((Interval 73 36 31 1 (122619204341189331113906012160)) ∧
(Interval 73 36 32 1 (365512466140639347423471206400))) ∧
((Interval 73 36 33 1 (70335249494428776833294008320)) ∧
((Interval 73 36 34 1 (-9950466280772782052773724160)) ∧
(Interval 73 36 35 1 (-372120043280482183827821690880)))))))) ∧
((((((Interval 127 84 0 1 (145527120088488655826469501492264960)) ∧
(Interval 127 84 1 1 (-24330281043565932740483579495055360))) ∧
((Interval 127 84 2 1 (13792360927834014737461437089710080)) ∧
(Interval 127 84 3 1 (8080120677587763466575037731962880)))) ∧
(((Interval 127 84 4 1 (3651148861471733815892603295498240)) ∧
(Interval 127 84 5 1 (-17268590301762407918998538472652800))) ∧
((Interval 127 84 6 1 (5826040859086914570588241778442240)) ∧
((Interval 127 84 7 1 (2282855145205041136605034331504640)) ∧
(Interval 127 84 8 1 (2385567160754108169498918157025280)))))) ∧
((((Interval 127 84 9 1 (1163430544974664706145119234949120)) ∧
(Interval 127 84 10 1 (-932194675998694741014696532377600))) ∧
((Interval 127 84 11 1 (582133879041814487027809171537920)) ∧
(Interval 127 84 12 1 (-40784863977016432424755742638080)))) ∧
(((Interval 127 84 13 1 (-42740185014424439254765786890240)) ∧
(Interval 127 84 14 1 (-37022086817897054375869132308480))) ∧
((Interval 127 84 15 1 (128840133240875884279598961131520)) ∧
((Interval 127 84 16 1 (137134620307951557009760006963200)) ∧
(Interval 127 84 17 1 (309583167723669098336208342220800))))))) ∧
(((((Interval 127 84 18 1 (353270836097306418894444114739200)) ∧
(Interval 127 84 19 1 (128840133240875884279598961131520))) ∧
((Interval 127 84 20 1 (271495629336513810401076487127040)) ∧
(Interval 127 84 21 1 (-41700497388791901359397257871360)))) ∧
(((Interval 127 84 22 1 (279781521951856997386406382796800)) ∧
(Interval 127 84 23 1 (-1063463645609538859267766416834560))) ∧
((Interval 127 84 24 1 (-42864959071244164851787848744960)) ∧
((Interval 127 84 25 1 (-38630086389670631591606778593280)) ∧
(Interval 127 84 26 1 (126107384793480371481015452958720)))))) ∧
((((Interval 127 84 27 1 (-2077945149202864743873662838374400)) ∧
(Interval 127 84 28 1 (-40832329493385918295394054307840))) ∧
((Interval 127 84 29 1 (123198208801354565710580243496960)) ∧
(Interval 127 84 30 1 (288479095459752164725739602575360)))) ∧
(((Interval 127 84 31 1 (309583167723669098336208342220800)) ∧
(Interval 127 84 32 1 (160703367049164494746519024435200))) ∧
((Interval 127 84 33 1 (123198208801354565710580243496960)) ∧
((Interval 127 84 34 1 (-18766309489155230749560385044480)) ∧
(Interval 127 84 35 1 (-932194675998694741014696532377600))))))))))) :=
⟨⟨⟨⟨⟨⟨⟨⟨(fastTicket 11 60 0 (515789424901299740426108928000000) (by decide +kernel)),
(fastTicket 11 60 1 (-85120143951179867605696512000000) (by decide +kernel))⟩,
⟨(fastTicket 11 60 2 (49044250735130413799099596800000) (by decide +kernel)),
(fastTicket 11 60 3 (28654576213667196711311769600000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 11 60 4 (12868034627996532306188697600000) (by decide +kernel)),
(fastTicket 11 60 5 (-61204786126367822488535040000000) (by decide +kernel))⟩,
⟨(fastTicket 11 60 6 (20535136239308994659745792000000) (by decide +kernel)),
⟨(fastTicket 11 60 7 (7968790399287655387260518400000) (by decide +kernel)),
(fastTicket 11 60 8 (8344400247392215531467571200000) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 11 60 9 (4027116201715034080306790400000) (by decide +kernel)),
(fastTicket 11 60 10 (-3261308197363213318225920000000) (by decide +kernel))⟩,
⟨(fastTicket 11 60 11 (2132104607677251965524377600000) (by decide +kernel)),
(fastTicket 11 60 12 (-142405675573458456281088000000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 11 60 13 (-149642534779801139832422400000) (by decide +kernel)),
(fastTicket 11 60 14 (-128199851157002239239782400000) (by decide +kernel))⟩,
⟨(fastTicket 11 60 15 (445114365238370233221120000000) (by decide +kernel)),
⟨(fastTicket 11 60 16 (478985296217719721007513600000) (by decide +kernel)),
(fastTicket 11 60 17 (1097876483282268073230336000000) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(fastTicket 11 60 18 (1248712240358724759296409600000) (by decide +kernel)),
(fastTicket 11 60 19 (445040546721453712185753600000) (by decide +kernel))⟩,
⟨(fastTicket 11 60 20 (951866694599071689709977600000) (by decide +kernel)),
(fastTicket 11 60 21 (-144000498494625174414950400000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 11 60 22 (986056293333067609669632000000) (by decide +kernel)),
(fastTicket 11 60 23 (-3723781454691122766938112000000) (by decide +kernel))⟩,
⟨(fastTicket 11 60 24 (-149695149619327255393075200000) (by decide +kernel)),
⟨(fastTicket 11 60 25 (-134536386798161978720256000000) (by decide +kernel)),
(fastTicket 11 60 26 (428961288590810780427878400000) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 11 60 27 (-7388964329209855186305024000000) (by decide +kernel)),
(fastTicket 11 60 28 (-142640204370677186376499200000) (by decide +kernel))⟩,
⟨(fastTicket 11 60 29 (423881798333614957736755200000) (by decide +kernel)),
(fastTicket 11 60 30 (1020131552411503478754508800000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 11 60 31 (1097876483282268073230336000000) (by decide +kernel)),
(fastTicket 11 60 32 (562503278369945822743756800000) (by decide +kernel))⟩,
⟨(fastTicket 11 60 33 (423935628394245373978214400000) (by decide +kernel)),
⟨(fastTicket 11 60 34 (-64439019984849328668672000000) (by decide +kernel)),
(fastTicket 11 60 35 (-3261308197363213318225920000000) (by decide +kernel))⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨(fastTicket 13 12 0 (911431720961258123427840000) (by decide +kernel)),
(fastTicket 13 12 1 (-41922632264468570717552640) (by decide +kernel))⟩,
⟨(fastTicket 13 12 2 (517456003391942024264417280) (by decide +kernel)),
(fastTicket 13 12 3 (-1821544428920254633082880) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 13 12 4 (17223185317114565980323840) (by decide +kernel)),
(fastTicket 13 12 5 (-169149667261011990172139520) (by decide +kernel))⟩,
⟨(fastTicket 13 12 6 (423796076514500454006128640) (by decide +kernel)),
⟨(fastTicket 13 12 7 (31687966947073439846891520) (by decide +kernel)),
(fastTicket 13 12 8 (25818057238872208284057600) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 13 12 9 (13191991671656956758589440) (by decide +kernel)),
(fastTicket 13 12 10 (-3173453420578810751877120) (by decide +kernel))⟩,
⟨(fastTicket 13 12 11 (164176699756430602964828160) (by decide +kernel)),
(fastTicket 13 12 12 (118189733521474914877440) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 13 12 13 (-37316060315035883274240) (by decide +kernel)),
(fastTicket 13 12 14 (-566214871007656673280) (by decide +kernel))⟩,
⟨(fastTicket 13 12 15 (-208897161789854145576960) (by decide +kernel)),
⟨(fastTicket 13 12 16 (9964050784836649211658240) (by decide +kernel)),
(fastTicket 13 12 17 (-492987477028387789209600) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(fastTicket 13 12 18 (8584937459186082345123840) (by decide +kernel)),
(fastTicket 13 12 19 (-169903723548430313717760) (by decide +kernel))⟩,
⟨(fastTicket 13 12 20 (19428850118646208565084160) (by decide +kernel)),
(fastTicket 13 12 21 (357188999223697546936320) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 13 12 22 (863209408195710009999360) (by decide +kernel)),
(fastTicket 13 12 23 (-55431786976084147600097280) (by decide +kernel))⟩,
⟨(fastTicket 13 12 24 (59379707638483444039680) (by decide +kernel)),
⟨(fastTicket 13 12 25 (85574123954900670873600) (by decide +kernel)),
(fastTicket 13 12 26 (48137014266495919718400) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 13 12 27 (-97902621539668208658677760) (by decide +kernel)),
(fastTicket 13 12 28 (356893660760428353945600) (by decide +kernel))⟩,
⟨(fastTicket 13 12 29 (206835158700556906659840) (by decide +kernel)),
(fastTicket 13 12 30 (17756962944846594236743680) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 13 12 31 (-741464106688819463454720) (by decide +kernel)),
(fastTicket 13 12 32 (5268142815749010924503040) (by decide +kernel))⟩,
⟨(fastTicket 13 12 33 (-178591364001142438625280) (by decide +kernel)),
⟨(fastTicket 13 12 34 (-61958335805857883750400) (by decide +kernel)),
(fastTicket 13 12 35 (8835335772773954208399360) (by decide +kernel))⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨(fastTicket 17 24 0 (782118507213159703468761415680) (by decide +kernel)),
(fastTicket 17 24 1 (-50576734126752255147748884480) (by decide +kernel))⟩,
⟨(fastTicket 17 24 2 (519349633866812266704776724480) (by decide +kernel)),
(fastTicket 17 24 3 (-16727392530408920030222745600) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 17 24 4 (8765913123258306412853329920) (by decide +kernel)),
(fastTicket 17 24 5 (-92808021352154873119270502400) (by decide +kernel))⟩,
⟨(fastTicket 17 24 6 (34664365976788395421492838400) (by decide +kernel)),
⟨(fastTicket 17 24 7 (12034289852719977683421757440) (by decide +kernel)),
(fastTicket 17 24 8 (12894209107666947489618984960) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 17 24 9 (5946795517065430866686115840) (by decide +kernel)),
(fastTicket 17 24 10 (-1937805905239550005660876800) (by decide +kernel))⟩,
⟨(fastTicket 17 24 11 (19354746251869408143542845440) (by decide +kernel)),
(fastTicket 17 24 12 (91187602631329846772367360) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 17 24 13 (79825190824319553959362560) (by decide +kernel)),
(fastTicket 17 24 14 (-73292197426395912874229760) (by decide +kernel))⟩,
⟨(fastTicket 17 24 15 (278635126481851320348180480) (by decide +kernel)),
⟨(fastTicket 17 24 16 (5250315552448270594820014080) (by decide +kernel)),
(fastTicket 17 24 17 (-640896265532908813418496000) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(fastTicket 17 24 18 (-123397907707571529811230720) (by decide +kernel)),
(fastTicket 17 24 19 (281003274009004808066826240) (by decide +kernel))⟩,
⟨(fastTicket 17 24 20 (10306191999756488476616294400) (by decide +kernel)),
(fastTicket 17 24 21 (105139684894590354692505600) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 17 24 22 (671717480709448767268454400) (by decide +kernel)),
(fastTicket 17 24 23 (-3451466252844608171142021120) (by decide +kernel))⟩,
⟨(fastTicket 17 24 24 (80144038582061884873113600) (by decide +kernel)),
⟨(fastTicket 17 24 25 (-87042161654134269699686400) (by decide +kernel)),
(fastTicket 17 24 26 (158806050709682032937533440) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 17 24 27 (-78244765930969833025201766400) (by decide +kernel)),
(fastTicket 17 24 28 (90344759015720738158018560) (by decide +kernel))⟩,
⟨(fastTicket 17 24 29 (218483479627986717596712960) (by decide +kernel)),
(fastTicket 17 24 30 (10669332903487155098049576960) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 17 24 31 (-640896265532908813418496000) (by decide +kernel)),
(fastTicket 17 24 32 (406302035670120781578240000) (by decide +kernel))⟩,
⟨(fastTicket 17 24 33 (214140167144279955776471040) (by decide +kernel)),
⟨(fastTicket 17 24 34 (-34245736053823589276712960) (by decide +kernel)),
(fastTicket 17 24 35 (-1937805905239550005660876800) (by decide +kernel))⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨(fastTicket 19 36 0 (5123893695591111454705582080000) (by decide +kernel)),
(fastTicket 19 36 1 (-846071050323816829692149760000) (by decide +kernel))⟩,
⟨(fastTicket 19 36 2 (535522487507353737740943360000) (by decide +kernel)),
(fastTicket 19 36 3 (284299352799121256994570240000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 19 36 4 (128284119583853781901639680000) (by decide +kernel)),
(fastTicket 19 36 5 (-776986403308969231889989632000) (by decide +kernel))⟩,
⟨(fastTicket 19 36 6 (2178710452237156100987682816000) (by decide +kernel)),
⟨(fastTicket 19 36 7 (214785452787835693131764858880) (by decide +kernel)),
(fastTicket 19 36 8 (175871880391162812463589621760) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 19 36 9 (135009249686361608161119436800) (by decide +kernel)),
(fastTicket 19 36 10 (-41262719502985842731652218880) (by decide +kernel))⟩,
⟨(fastTicket 19 36 11 (215885879304488538411085332480) (by decide +kernel)),
(fastTicket 19 36 12 (-3859871426135387965646438400) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 19 36 13 (-3033339190447643949048791040) (by decide +kernel)),
(fastTicket 19 36 14 (-3242866224784897257127280640) (by decide +kernel))⟩,
⟨(fastTicket 19 36 15 (9279423804393155702292480000) (by decide +kernel)),
⟨(fastTicket 19 36 16 (15587394774682881214371594240) (by decide +kernel)),
(fastTicket 19 36 17 (13757916601337945774169784320) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(fastTicket 19 36 18 (131643310228449680530656460800) (by decide +kernel)),
(fastTicket 19 36 19 (9203581394538378160106373120) (by decide +kernel))⟩,
⟨(fastTicket 19 36 20 (25442301235954324332431278080) (by decide +kernel)),
(fastTicket 19 36 21 (-4782955705085121275646443520) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 19 36 22 (12390635919999630845946101760) (by decide +kernel)),
(fastTicket 19 36 23 (-394839309827952670936431329280) (by decide +kernel))⟩,
⟨(fastTicket 19 36 24 (-3099397453181183839206113280) (by decide +kernel)),
⟨(fastTicket 19 36 25 (-2794588021378074663714816000) (by decide +kernel)),
(fastTicket 19 36 26 (14091832329091250315172249600) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 19 36 27 (-99428024250985984525514833920) (by decide +kernel)),
(fastTicket 19 36 28 (-3793532148240454899927613440) (by decide +kernel))⟩,
⟨(fastTicket 19 36 29 (11432573746541401234955304960) (by decide +kernel)),
(fastTicket 19 36 30 (21636866038677190020106813440) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 19 36 31 (13341355470036364895012782080) (by decide +kernel)),
(fastTicket 19 36 32 (60362295719378247461162188800) (by decide +kernel))⟩,
⟨(fastTicket 19 36 33 (11441957925413376896438108160) (by decide +kernel)),
⟨(fastTicket 19 36 34 (-2117795286794111538450923520) (by decide +kernel)),
(fastTicket 19 36 35 (-41163478231606545117201039360) (by decide +kernel))⟩⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨⟨(fastTicket 31 60 0 (2835273108082562966237478912000000) (by decide +kernel)),
(fastTicket 31 60 1 (-475610598800521901643084595200000) (by decide +kernel))⟩,
⟨(fastTicket 31 60 2 (278988267331827679540543488000000) (by decide +kernel)),
(fastTicket 31 60 3 (156197060864583124453215436800000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 31 60 4 (72112199490535480849229414400000) (by decide +kernel)),
(fastTicket 31 60 5 (-336440174637628830945116160000000) (by decide +kernel))⟩,
⟨(fastTicket 31 60 6 (118107830541964559477479833600000) (by decide +kernel)),
⟨(fastTicket 31 60 7 (44780421829109240364112281600000) (by decide +kernel)),
(fastTicket 31 60 8 (46988292340366138905565593600000) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 31 60 9 (22775274039003585875804160000000) (by decide +kernel)),
(fastTicket 31 60 10 (-18222628306533406193221632000000) (by decide +kernel))⟩,
⟨(fastTicket 31 60 11 (12027469212493201398929817600000) (by decide +kernel)),
(fastTicket 31 60 12 (-794259918983222655241420800000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 31 60 13 (-835809611906841811668172800000) (by decide +kernel)),
(fastTicket 31 60 14 (-736550260420030388187955200000) (by decide +kernel))⟩,
⟨(fastTicket 31 60 15 (2545056237675284128176537600000) (by decide +kernel)),
⟨(fastTicket 31 60 16 (2780595978043350248010547200000) (by decide +kernel)),
(fastTicket 31 60 17 (5984561718949544998207488000000) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(fastTicket 31 60 18 (7125836330859403329876787200000) (by decide +kernel)),
(fastTicket 31 60 19 (2545056237675284128176537600000) (by decide +kernel))⟩,
⟨(fastTicket 31 60 20 (5513328067455472764557721600000) (by decide +kernel)),
(fastTicket 31 60 21 (-810592438584181108978483200000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 31 60 22 (5525839041420343360094208000000) (by decide +kernel)),
(fastTicket 31 60 23 (-21592881849770549361141350400000) (by decide +kernel))⟩,
⟨(fastTicket 31 60 24 (-837935229007793147609088000000) (by decide +kernel)),
⟨(fastTicket 31 60 25 (-770526913949911632524083200000) (by decide +kernel)),
(fastTicket 31 60 26 (2474127000749038205140992000000) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 31 60 27 (-42032130671461797294243840000000) (by decide +kernel)),
(fastTicket 31 60 28 (-794744199890657546128588800000) (by decide +kernel))⟩,
⟨(fastTicket 31 60 29 (2424214682892094766107852800000) (by decide +kernel)),
(fastTicket 31 60 30 (5872864322110078607110963200000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 31 60 31 (5984561718949544998207488000000) (by decide +kernel)),
(fastTicket 31 60 32 (3289269676916031169757184000000) (by decide +kernel))⟩,
⟨(fastTicket 31 60 33 (2424214682892094766107852800000) (by decide +kernel)),
⟨(fastTicket 31 60 34 (-373866601609639960510464000000) (by decide +kernel)),
(fastTicket 31 60 35 (-18222628306533406193221632000000) (by decide +kernel))⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨(fastTicket 43 84 0 (57743029258018598819761658831831040) (by decide +kernel)),
(fastTicket 43 84 1 (-9596353878694280920581379750625280) (by decide +kernel))⟩,
⟨(fastTicket 43 84 2 (4957159850792892936857232636641280) (by decide +kernel)),
(fastTicket 43 84 3 (3234431185919660037039297291878400) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 43 84 4 (1434129421151731751118582432399360) (by decide +kernel)),
(fastTicket 43 84 5 (-6851923644425076451104403960627200) (by decide +kernel))⟩,
⟨(fastTicket 43 84 6 (2082625459375832836023415681843200) (by decide +kernel)),
⟨(fastTicket 43 84 7 (896396604842828438257836931153920) (by decide +kernel)),
(fastTicket 43 84 8 (924503935235076583787006357667840) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 43 84 9 (456440648312628772608489711206400) (by decide +kernel)),
(fastTicket 43 84 10 (-367676393819704249830704205004800) (by decide +kernel))⟩,
⟨(fastTicket 43 84 11 (193631790174037356982925273333760) (by decide +kernel)),
(fastTicket 43 84 12 (-16146668010716759363319748362240) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 43 84 13 (-16698566250698789983112449228800) (by decide +kernel)),
(fastTicket 43 84 14 (-14364316605791623671147072061440) (by decide +kernel))⟩,
⟨(fastTicket 43 84 15 (49652508959614760218238889492480) (by decide +kernel)),
⟨(fastTicket 43 84 16 (49072092198700472715546061701120) (by decide +kernel)),
(fastTicket 43 84 17 (123924566510331802185413689344000) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(fastTicket 43 84 18 (127110011421042729041553040343040) (by decide +kernel)),
(fastTicket 43 84 19 (49647561162682209466577049354240) (by decide +kernel))⟩,
⟨(fastTicket 43 84 20 (97068315585282470207218494996480) (by decide +kernel)),
(fastTicket 43 84 21 (-16472625375985391506266060226560) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 43 84 22 (109894974800898984760044630835200) (by decide +kernel)),
(fastTicket 43 84 23 (-378816759571625403951406299217920) (by decide +kernel))⟩,
⟨(fastTicket 43 84 24 (-16740093523259902805665225113600) (by decide +kernel)),
⟨(fastTicket 43 84 25 (-14839620913279531306483407912960) (by decide +kernel)),
(fastTicket 43 84 26 (49157507755573317361391810641920) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 43 84 27 (-746841408782356751315590604390400) (by decide +kernel)),
(fastTicket 43 84 28 (-16179566207953483703660461424640) (by decide +kernel))⟩,
⟨(fastTicket 43 84 29 (48070925089402660969865533194240) (by decide +kernel)),
(fastTicket 43 84 30 (101933836382795215312561530470400) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 43 84 31 (123924566510331802185413689344000) (by decide +kernel)),
(fastTicket 43 84 32 (56976020281522681395058279710720) (by decide +kernel))⟩,
⟨(fastTicket 43 84 33 (48073127193631481484266050682880) (by decide +kernel)),
⟨(fastTicket 43 84 34 (-7245723402986833958088348794880) (by decide +kernel)),
(fastTicket 43 84 35 (-367676393819704249830704205004800) (by decide +kernel))⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨(fastTicket 73 36 0 (35742349835808202466610999459840) (by decide +kernel)),
(fastTicket 73 36 1 (-5950477028520278088701926440960) (by decide +kernel))⟩,
⟨(fastTicket 73 36 2 (3805889484728015538501011374080) (by decide +kernel)),
(fastTicket 73 36 3 (1970259120151223997441245184000) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 73 36 4 (919751405717359114856945418240) (by decide +kernel)),
(fastTicket 73 36 5 (-6830946802155190222489638666240) (by decide +kernel))⟩,
⟨(fastTicket 73 36 6 (13372765432638390881421298237440) (by decide +kernel)),
⟨(fastTicket 73 36 7 (1295575248194951419152952197120) (by decide +kernel)),
(fastTicket 73 36 8 (1175151922981982679665171496960) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 73 36 9 (622747759002187469447925596160) (by decide +kernel)),
(fastTicket 73 36 10 (-372120043280482183827821690880) (by decide +kernel))⟩,
⟨(fastTicket 73 36 11 (1242844247612649321269632696320) (by decide +kernel)),
(fastTicket 73 36 12 (-23356323046329772102731694080) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 73 36 13 (-20905002957746585648863641600) (by decide +kernel)),
(fastTicket 73 36 14 (-20444349116933090694376980480) (by decide +kernel))⟩,
⟨(fastTicket 73 36 15 (64201648105229739046773719040) (by decide +kernel)),
⟨(fastTicket 73 36 16 (75570199649628586805412495360) (by decide +kernel)),
(fastTicket 73 36 17 (121916500853702094243779051520) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(fastTicket 73 36 18 (813263928921101193233395875840) (by decide +kernel)),
(fastTicket 73 36 19 (64201648105229739046773719040) (by decide +kernel))⟩,
⟨(fastTicket 73 36 20 (154444078626854046030951874560) (by decide +kernel)),
(fastTicket 73 36 21 (-22259358165074741798035783680) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 73 36 22 (109571635160473830371308339200) (by decide +kernel)),
(fastTicket 73 36 23 (-2437419257353733168802299904000) (by decide +kernel))⟩,
⟨(fastTicket 73 36 24 (-21051128135736060148375879680) (by decide +kernel)),
⟨(fastTicket 73 36 25 (-18598376324709935624780513280) (by decide +kernel)),
(fastTicket 73 36 26 (67529583246591733079652433920) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 73 36 27 (-829285355265860485450385326080) (by decide +kernel)),
(fastTicket 73 36 28 (-23290068911618030838963240960) (by decide +kernel))⟩,
⟨(fastTicket 73 36 29 (70335249494428776833294008320) (by decide +kernel)),
(fastTicket 73 36 30 (144114736751990433350858833920) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 73 36 31 (122619204341189331113906012160) (by decide +kernel)),
(fastTicket 73 36 32 (365512466140639347423471206400) (by decide +kernel))⟩,
⟨(fastTicket 73 36 33 (70335249494428776833294008320) (by decide +kernel)),
⟨(fastTicket 73 36 34 (-9950466280772782052773724160) (by decide +kernel)),
(fastTicket 73 36 35 (-372120043280482183827821690880) (by decide +kernel))⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨(fastTicket 127 84 0 (145527120088488655826469501492264960) (by decide +kernel)),
(fastTicket 127 84 1 (-24330281043565932740483579495055360) (by decide +kernel))⟩,
⟨(fastTicket 127 84 2 (13792360927834014737461437089710080) (by decide +kernel)),
(fastTicket 127 84 3 (8080120677587763466575037731962880) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 127 84 4 (3651148861471733815892603295498240) (by decide +kernel)),
(fastTicket 127 84 5 (-17268590301762407918998538472652800) (by decide +kernel))⟩,
⟨(fastTicket 127 84 6 (5826040859086914570588241778442240) (by decide +kernel)),
⟨(fastTicket 127 84 7 (2282855145205041136605034331504640) (by decide +kernel)),
(fastTicket 127 84 8 (2385567160754108169498918157025280) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 127 84 9 (1163430544974664706145119234949120) (by decide +kernel)),
(fastTicket 127 84 10 (-932194675998694741014696532377600) (by decide +kernel))⟩,
⟨(fastTicket 127 84 11 (582133879041814487027809171537920) (by decide +kernel)),
(fastTicket 127 84 12 (-40784863977016432424755742638080) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 127 84 13 (-42740185014424439254765786890240) (by decide +kernel)),
(fastTicket 127 84 14 (-37022086817897054375869132308480) (by decide +kernel))⟩,
⟨(fastTicket 127 84 15 (128840133240875884279598961131520) (by decide +kernel)),
⟨(fastTicket 127 84 16 (137134620307951557009760006963200) (by decide +kernel)),
(fastTicket 127 84 17 (309583167723669098336208342220800) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(fastTicket 127 84 18 (353270836097306418894444114739200) (by decide +kernel)),
(fastTicket 127 84 19 (128840133240875884279598961131520) (by decide +kernel))⟩,
⟨(fastTicket 127 84 20 (271495629336513810401076487127040) (by decide +kernel)),
(fastTicket 127 84 21 (-41700497388791901359397257871360) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 127 84 22 (279781521951856997386406382796800) (by decide +kernel)),
(fastTicket 127 84 23 (-1063463645609538859267766416834560) (by decide +kernel))⟩,
⟨(fastTicket 127 84 24 (-42864959071244164851787848744960) (by decide +kernel)),
⟨(fastTicket 127 84 25 (-38630086389670631591606778593280) (by decide +kernel)),
(fastTicket 127 84 26 (126107384793480371481015452958720) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(fastTicket 127 84 27 (-2077945149202864743873662838374400) (by decide +kernel)),
(fastTicket 127 84 28 (-40832329493385918295394054307840) (by decide +kernel))⟩,
⟨(fastTicket 127 84 29 (123198208801354565710580243496960) (by decide +kernel)),
(fastTicket 127 84 30 (288479095459752164725739602575360) (by decide +kernel))⟩⟩,
⟨⟨(fastTicket 127 84 31 (309583167723669098336208342220800) (by decide +kernel)),
(fastTicket 127 84 32 (160703367049164494746519024435200) (by decide +kernel))⟩,
⟨(fastTicket 127 84 33 (123198208801354565710580243496960) (by decide +kernel)),
⟨(fastTicket 127 84 34 (-18766309489155230749560385044480) (by decide +kernel)),
(fastTicket 127 84 35 (-932194675998694741014696532377600) (by decide +kernel))⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem row11_0 : Interval 11 60 0 1 (515789424901299740426108928000000) := rowsVerified.1.1.1.1.1.1.1.1
theorem row11_1 : Interval 11 60 1 1 (-85120143951179867605696512000000) := rowsVerified.1.1.1.1.1.1.1.2
theorem row11_2 : Interval 11 60 2 1 (49044250735130413799099596800000) := rowsVerified.1.1.1.1.1.1.2.1
theorem row11_3 : Interval 11 60 3 1 (28654576213667196711311769600000) := rowsVerified.1.1.1.1.1.1.2.2
theorem row11_4 : Interval 11 60 4 1 (12868034627996532306188697600000) := rowsVerified.1.1.1.1.1.2.1.1
theorem row11_5 : Interval 11 60 5 1 (-61204786126367822488535040000000) := rowsVerified.1.1.1.1.1.2.1.2
theorem row11_6 : Interval 11 60 6 1 (20535136239308994659745792000000) := rowsVerified.1.1.1.1.1.2.2.1
theorem row11_7 : Interval 11 60 7 1 (7968790399287655387260518400000) := rowsVerified.1.1.1.1.1.2.2.2.1
theorem row11_8 : Interval 11 60 8 1 (8344400247392215531467571200000) := rowsVerified.1.1.1.1.1.2.2.2.2
theorem row11_9 : Interval 11 60 9 1 (4027116201715034080306790400000) := rowsVerified.1.1.1.1.2.1.1.1
theorem row11_10 : Interval 11 60 10 1 (-3261308197363213318225920000000) := rowsVerified.1.1.1.1.2.1.1.2
theorem row11_11 : Interval 11 60 11 1 (2132104607677251965524377600000) := rowsVerified.1.1.1.1.2.1.2.1
theorem row11_12 : Interval 11 60 12 1 (-142405675573458456281088000000) := rowsVerified.1.1.1.1.2.1.2.2
theorem row11_13 : Interval 11 60 13 1 (-149642534779801139832422400000) := rowsVerified.1.1.1.1.2.2.1.1
theorem row11_14 : Interval 11 60 14 1 (-128199851157002239239782400000) := rowsVerified.1.1.1.1.2.2.1.2
theorem row11_15 : Interval 11 60 15 1 (445114365238370233221120000000) := rowsVerified.1.1.1.1.2.2.2.1
theorem row11_16 : Interval 11 60 16 1 (478985296217719721007513600000) := rowsVerified.1.1.1.1.2.2.2.2.1
theorem row11_17 : Interval 11 60 17 1 (1097876483282268073230336000000) := rowsVerified.1.1.1.1.2.2.2.2.2
theorem row11_18 : Interval 11 60 18 1 (1248712240358724759296409600000) := rowsVerified.1.1.1.2.1.1.1.1
theorem row11_19 : Interval 11 60 19 1 (445040546721453712185753600000) := rowsVerified.1.1.1.2.1.1.1.2
theorem row11_20 : Interval 11 60 20 1 (951866694599071689709977600000) := rowsVerified.1.1.1.2.1.1.2.1
theorem row11_21 : Interval 11 60 21 1 (-144000498494625174414950400000) := rowsVerified.1.1.1.2.1.1.2.2
theorem row11_22 : Interval 11 60 22 1 (986056293333067609669632000000) := rowsVerified.1.1.1.2.1.2.1.1
theorem row11_23 : Interval 11 60 23 1 (-3723781454691122766938112000000) := rowsVerified.1.1.1.2.1.2.1.2
theorem row11_24 : Interval 11 60 24 1 (-149695149619327255393075200000) := rowsVerified.1.1.1.2.1.2.2.1
theorem row11_25 : Interval 11 60 25 1 (-134536386798161978720256000000) := rowsVerified.1.1.1.2.1.2.2.2.1
theorem row11_26 : Interval 11 60 26 1 (428961288590810780427878400000) := rowsVerified.1.1.1.2.1.2.2.2.2
theorem row11_27 : Interval 11 60 27 1 (-7388964329209855186305024000000) := rowsVerified.1.1.1.2.2.1.1.1
theorem row11_28 : Interval 11 60 28 1 (-142640204370677186376499200000) := rowsVerified.1.1.1.2.2.1.1.2
theorem row11_29 : Interval 11 60 29 1 (423881798333614957736755200000) := rowsVerified.1.1.1.2.2.1.2.1
theorem row11_30 : Interval 11 60 30 1 (1020131552411503478754508800000) := rowsVerified.1.1.1.2.2.1.2.2
theorem row11_31 : Interval 11 60 31 1 (1097876483282268073230336000000) := rowsVerified.1.1.1.2.2.2.1.1
theorem row11_32 : Interval 11 60 32 1 (562503278369945822743756800000) := rowsVerified.1.1.1.2.2.2.1.2
theorem row11_33 : Interval 11 60 33 1 (423935628394245373978214400000) := rowsVerified.1.1.1.2.2.2.2.1
theorem row11_34 : Interval 11 60 34 1 (-64439019984849328668672000000) := rowsVerified.1.1.1.2.2.2.2.2.1
theorem row11_35 : Interval 11 60 35 1 (-3261308197363213318225920000000) := rowsVerified.1.1.1.2.2.2.2.2.2
theorem row13_0 : Interval 13 12 0 1 (911431720961258123427840000) := rowsVerified.1.1.2.1.1.1.1.1
theorem row13_1 : Interval 13 12 1 1 (-41922632264468570717552640) := rowsVerified.1.1.2.1.1.1.1.2
theorem row13_2 : Interval 13 12 2 1 (517456003391942024264417280) := rowsVerified.1.1.2.1.1.1.2.1
theorem row13_3 : Interval 13 12 3 1 (-1821544428920254633082880) := rowsVerified.1.1.2.1.1.1.2.2
theorem row13_4 : Interval 13 12 4 1 (17223185317114565980323840) := rowsVerified.1.1.2.1.1.2.1.1
theorem row13_5 : Interval 13 12 5 1 (-169149667261011990172139520) := rowsVerified.1.1.2.1.1.2.1.2
theorem row13_6 : Interval 13 12 6 1 (423796076514500454006128640) := rowsVerified.1.1.2.1.1.2.2.1
theorem row13_7 : Interval 13 12 7 1 (31687966947073439846891520) := rowsVerified.1.1.2.1.1.2.2.2.1
theorem row13_8 : Interval 13 12 8 1 (25818057238872208284057600) := rowsVerified.1.1.2.1.1.2.2.2.2
theorem row13_9 : Interval 13 12 9 1 (13191991671656956758589440) := rowsVerified.1.1.2.1.2.1.1.1
theorem row13_10 : Interval 13 12 10 1 (-3173453420578810751877120) := rowsVerified.1.1.2.1.2.1.1.2
theorem row13_11 : Interval 13 12 11 1 (164176699756430602964828160) := rowsVerified.1.1.2.1.2.1.2.1
theorem row13_12 : Interval 13 12 12 1 (118189733521474914877440) := rowsVerified.1.1.2.1.2.1.2.2
theorem row13_13 : Interval 13 12 13 1 (-37316060315035883274240) := rowsVerified.1.1.2.1.2.2.1.1
theorem row13_14 : Interval 13 12 14 1 (-566214871007656673280) := rowsVerified.1.1.2.1.2.2.1.2
theorem row13_15 : Interval 13 12 15 1 (-208897161789854145576960) := rowsVerified.1.1.2.1.2.2.2.1
theorem row13_16 : Interval 13 12 16 1 (9964050784836649211658240) := rowsVerified.1.1.2.1.2.2.2.2.1
theorem row13_17 : Interval 13 12 17 1 (-492987477028387789209600) := rowsVerified.1.1.2.1.2.2.2.2.2
theorem row13_18 : Interval 13 12 18 1 (8584937459186082345123840) := rowsVerified.1.1.2.2.1.1.1.1
theorem row13_19 : Interval 13 12 19 1 (-169903723548430313717760) := rowsVerified.1.1.2.2.1.1.1.2
theorem row13_20 : Interval 13 12 20 1 (19428850118646208565084160) := rowsVerified.1.1.2.2.1.1.2.1
theorem row13_21 : Interval 13 12 21 1 (357188999223697546936320) := rowsVerified.1.1.2.2.1.1.2.2
theorem row13_22 : Interval 13 12 22 1 (863209408195710009999360) := rowsVerified.1.1.2.2.1.2.1.1
theorem row13_23 : Interval 13 12 23 1 (-55431786976084147600097280) := rowsVerified.1.1.2.2.1.2.1.2
theorem row13_24 : Interval 13 12 24 1 (59379707638483444039680) := rowsVerified.1.1.2.2.1.2.2.1
theorem row13_25 : Interval 13 12 25 1 (85574123954900670873600) := rowsVerified.1.1.2.2.1.2.2.2.1
theorem row13_26 : Interval 13 12 26 1 (48137014266495919718400) := rowsVerified.1.1.2.2.1.2.2.2.2
theorem row13_27 : Interval 13 12 27 1 (-97902621539668208658677760) := rowsVerified.1.1.2.2.2.1.1.1
theorem row13_28 : Interval 13 12 28 1 (356893660760428353945600) := rowsVerified.1.1.2.2.2.1.1.2
theorem row13_29 : Interval 13 12 29 1 (206835158700556906659840) := rowsVerified.1.1.2.2.2.1.2.1
theorem row13_30 : Interval 13 12 30 1 (17756962944846594236743680) := rowsVerified.1.1.2.2.2.1.2.2
theorem row13_31 : Interval 13 12 31 1 (-741464106688819463454720) := rowsVerified.1.1.2.2.2.2.1.1
theorem row13_32 : Interval 13 12 32 1 (5268142815749010924503040) := rowsVerified.1.1.2.2.2.2.1.2
theorem row13_33 : Interval 13 12 33 1 (-178591364001142438625280) := rowsVerified.1.1.2.2.2.2.2.1
theorem row13_34 : Interval 13 12 34 1 (-61958335805857883750400) := rowsVerified.1.1.2.2.2.2.2.2.1
theorem row13_35 : Interval 13 12 35 1 (8835335772773954208399360) := rowsVerified.1.1.2.2.2.2.2.2.2
theorem row17_0 : Interval 17 24 0 1 (782118507213159703468761415680) := rowsVerified.1.2.1.1.1.1.1.1
theorem row17_1 : Interval 17 24 1 1 (-50576734126752255147748884480) := rowsVerified.1.2.1.1.1.1.1.2
theorem row17_2 : Interval 17 24 2 1 (519349633866812266704776724480) := rowsVerified.1.2.1.1.1.1.2.1
theorem row17_3 : Interval 17 24 3 1 (-16727392530408920030222745600) := rowsVerified.1.2.1.1.1.1.2.2
theorem row17_4 : Interval 17 24 4 1 (8765913123258306412853329920) := rowsVerified.1.2.1.1.1.2.1.1
theorem row17_5 : Interval 17 24 5 1 (-92808021352154873119270502400) := rowsVerified.1.2.1.1.1.2.1.2
theorem row17_6 : Interval 17 24 6 1 (34664365976788395421492838400) := rowsVerified.1.2.1.1.1.2.2.1
theorem row17_7 : Interval 17 24 7 1 (12034289852719977683421757440) := rowsVerified.1.2.1.1.1.2.2.2.1
theorem row17_8 : Interval 17 24 8 1 (12894209107666947489618984960) := rowsVerified.1.2.1.1.1.2.2.2.2
theorem row17_9 : Interval 17 24 9 1 (5946795517065430866686115840) := rowsVerified.1.2.1.1.2.1.1.1
theorem row17_10 : Interval 17 24 10 1 (-1937805905239550005660876800) := rowsVerified.1.2.1.1.2.1.1.2
theorem row17_11 : Interval 17 24 11 1 (19354746251869408143542845440) := rowsVerified.1.2.1.1.2.1.2.1
theorem row17_12 : Interval 17 24 12 1 (91187602631329846772367360) := rowsVerified.1.2.1.1.2.1.2.2
theorem row17_13 : Interval 17 24 13 1 (79825190824319553959362560) := rowsVerified.1.2.1.1.2.2.1.1
theorem row17_14 : Interval 17 24 14 1 (-73292197426395912874229760) := rowsVerified.1.2.1.1.2.2.1.2
theorem row17_15 : Interval 17 24 15 1 (278635126481851320348180480) := rowsVerified.1.2.1.1.2.2.2.1
theorem row17_16 : Interval 17 24 16 1 (5250315552448270594820014080) := rowsVerified.1.2.1.1.2.2.2.2.1
theorem row17_17 : Interval 17 24 17 1 (-640896265532908813418496000) := rowsVerified.1.2.1.1.2.2.2.2.2
theorem row17_18 : Interval 17 24 18 1 (-123397907707571529811230720) := rowsVerified.1.2.1.2.1.1.1.1
theorem row17_19 : Interval 17 24 19 1 (281003274009004808066826240) := rowsVerified.1.2.1.2.1.1.1.2
theorem row17_20 : Interval 17 24 20 1 (10306191999756488476616294400) := rowsVerified.1.2.1.2.1.1.2.1
theorem row17_21 : Interval 17 24 21 1 (105139684894590354692505600) := rowsVerified.1.2.1.2.1.1.2.2
theorem row17_22 : Interval 17 24 22 1 (671717480709448767268454400) := rowsVerified.1.2.1.2.1.2.1.1
theorem row17_23 : Interval 17 24 23 1 (-3451466252844608171142021120) := rowsVerified.1.2.1.2.1.2.1.2
theorem row17_24 : Interval 17 24 24 1 (80144038582061884873113600) := rowsVerified.1.2.1.2.1.2.2.1
theorem row17_25 : Interval 17 24 25 1 (-87042161654134269699686400) := rowsVerified.1.2.1.2.1.2.2.2.1
theorem row17_26 : Interval 17 24 26 1 (158806050709682032937533440) := rowsVerified.1.2.1.2.1.2.2.2.2
theorem row17_27 : Interval 17 24 27 1 (-78244765930969833025201766400) := rowsVerified.1.2.1.2.2.1.1.1
theorem row17_28 : Interval 17 24 28 1 (90344759015720738158018560) := rowsVerified.1.2.1.2.2.1.1.2
theorem row17_29 : Interval 17 24 29 1 (218483479627986717596712960) := rowsVerified.1.2.1.2.2.1.2.1
theorem row17_30 : Interval 17 24 30 1 (10669332903487155098049576960) := rowsVerified.1.2.1.2.2.1.2.2
theorem row17_31 : Interval 17 24 31 1 (-640896265532908813418496000) := rowsVerified.1.2.1.2.2.2.1.1
theorem row17_32 : Interval 17 24 32 1 (406302035670120781578240000) := rowsVerified.1.2.1.2.2.2.1.2
theorem row17_33 : Interval 17 24 33 1 (214140167144279955776471040) := rowsVerified.1.2.1.2.2.2.2.1
theorem row17_34 : Interval 17 24 34 1 (-34245736053823589276712960) := rowsVerified.1.2.1.2.2.2.2.2.1
theorem row17_35 : Interval 17 24 35 1 (-1937805905239550005660876800) := rowsVerified.1.2.1.2.2.2.2.2.2
theorem row19_0 : Interval 19 36 0 1 (5123893695591111454705582080000) := rowsVerified.1.2.2.1.1.1.1.1
theorem row19_1 : Interval 19 36 1 1 (-846071050323816829692149760000) := rowsVerified.1.2.2.1.1.1.1.2
theorem row19_2 : Interval 19 36 2 1 (535522487507353737740943360000) := rowsVerified.1.2.2.1.1.1.2.1
theorem row19_3 : Interval 19 36 3 1 (284299352799121256994570240000) := rowsVerified.1.2.2.1.1.1.2.2
theorem row19_4 : Interval 19 36 4 1 (128284119583853781901639680000) := rowsVerified.1.2.2.1.1.2.1.1
theorem row19_5 : Interval 19 36 5 1 (-776986403308969231889989632000) := rowsVerified.1.2.2.1.1.2.1.2
theorem row19_6 : Interval 19 36 6 1 (2178710452237156100987682816000) := rowsVerified.1.2.2.1.1.2.2.1
theorem row19_7 : Interval 19 36 7 1 (214785452787835693131764858880) := rowsVerified.1.2.2.1.1.2.2.2.1
theorem row19_8 : Interval 19 36 8 1 (175871880391162812463589621760) := rowsVerified.1.2.2.1.1.2.2.2.2
theorem row19_9 : Interval 19 36 9 1 (135009249686361608161119436800) := rowsVerified.1.2.2.1.2.1.1.1
theorem row19_10 : Interval 19 36 10 1 (-41262719502985842731652218880) := rowsVerified.1.2.2.1.2.1.1.2
theorem row19_11 : Interval 19 36 11 1 (215885879304488538411085332480) := rowsVerified.1.2.2.1.2.1.2.1
theorem row19_12 : Interval 19 36 12 1 (-3859871426135387965646438400) := rowsVerified.1.2.2.1.2.1.2.2
theorem row19_13 : Interval 19 36 13 1 (-3033339190447643949048791040) := rowsVerified.1.2.2.1.2.2.1.1
theorem row19_14 : Interval 19 36 14 1 (-3242866224784897257127280640) := rowsVerified.1.2.2.1.2.2.1.2
theorem row19_15 : Interval 19 36 15 1 (9279423804393155702292480000) := rowsVerified.1.2.2.1.2.2.2.1
theorem row19_16 : Interval 19 36 16 1 (15587394774682881214371594240) := rowsVerified.1.2.2.1.2.2.2.2.1
theorem row19_17 : Interval 19 36 17 1 (13757916601337945774169784320) := rowsVerified.1.2.2.1.2.2.2.2.2
theorem row19_18 : Interval 19 36 18 1 (131643310228449680530656460800) := rowsVerified.1.2.2.2.1.1.1.1
theorem row19_19 : Interval 19 36 19 1 (9203581394538378160106373120) := rowsVerified.1.2.2.2.1.1.1.2
theorem row19_20 : Interval 19 36 20 1 (25442301235954324332431278080) := rowsVerified.1.2.2.2.1.1.2.1
theorem row19_21 : Interval 19 36 21 1 (-4782955705085121275646443520) := rowsVerified.1.2.2.2.1.1.2.2
theorem row19_22 : Interval 19 36 22 1 (12390635919999630845946101760) := rowsVerified.1.2.2.2.1.2.1.1
theorem row19_23 : Interval 19 36 23 1 (-394839309827952670936431329280) := rowsVerified.1.2.2.2.1.2.1.2
theorem row19_24 : Interval 19 36 24 1 (-3099397453181183839206113280) := rowsVerified.1.2.2.2.1.2.2.1
theorem row19_25 : Interval 19 36 25 1 (-2794588021378074663714816000) := rowsVerified.1.2.2.2.1.2.2.2.1
theorem row19_26 : Interval 19 36 26 1 (14091832329091250315172249600) := rowsVerified.1.2.2.2.1.2.2.2.2
theorem row19_27 : Interval 19 36 27 1 (-99428024250985984525514833920) := rowsVerified.1.2.2.2.2.1.1.1
theorem row19_28 : Interval 19 36 28 1 (-3793532148240454899927613440) := rowsVerified.1.2.2.2.2.1.1.2
theorem row19_29 : Interval 19 36 29 1 (11432573746541401234955304960) := rowsVerified.1.2.2.2.2.1.2.1
theorem row19_30 : Interval 19 36 30 1 (21636866038677190020106813440) := rowsVerified.1.2.2.2.2.1.2.2
theorem row19_31 : Interval 19 36 31 1 (13341355470036364895012782080) := rowsVerified.1.2.2.2.2.2.1.1
theorem row19_32 : Interval 19 36 32 1 (60362295719378247461162188800) := rowsVerified.1.2.2.2.2.2.1.2
theorem row19_33 : Interval 19 36 33 1 (11441957925413376896438108160) := rowsVerified.1.2.2.2.2.2.2.1
theorem row19_34 : Interval 19 36 34 1 (-2117795286794111538450923520) := rowsVerified.1.2.2.2.2.2.2.2.1
theorem row19_35 : Interval 19 36 35 1 (-41163478231606545117201039360) := rowsVerified.1.2.2.2.2.2.2.2.2
theorem row31_0 : Interval 31 60 0 1 (2835273108082562966237478912000000) := rowsVerified.2.1.1.1.1.1.1.1
theorem row31_1 : Interval 31 60 1 1 (-475610598800521901643084595200000) := rowsVerified.2.1.1.1.1.1.1.2
theorem row31_2 : Interval 31 60 2 1 (278988267331827679540543488000000) := rowsVerified.2.1.1.1.1.1.2.1
theorem row31_3 : Interval 31 60 3 1 (156197060864583124453215436800000) := rowsVerified.2.1.1.1.1.1.2.2
theorem row31_4 : Interval 31 60 4 1 (72112199490535480849229414400000) := rowsVerified.2.1.1.1.1.2.1.1
theorem row31_5 : Interval 31 60 5 1 (-336440174637628830945116160000000) := rowsVerified.2.1.1.1.1.2.1.2
theorem row31_6 : Interval 31 60 6 1 (118107830541964559477479833600000) := rowsVerified.2.1.1.1.1.2.2.1
theorem row31_7 : Interval 31 60 7 1 (44780421829109240364112281600000) := rowsVerified.2.1.1.1.1.2.2.2.1
theorem row31_8 : Interval 31 60 8 1 (46988292340366138905565593600000) := rowsVerified.2.1.1.1.1.2.2.2.2
theorem row31_9 : Interval 31 60 9 1 (22775274039003585875804160000000) := rowsVerified.2.1.1.1.2.1.1.1
theorem row31_10 : Interval 31 60 10 1 (-18222628306533406193221632000000) := rowsVerified.2.1.1.1.2.1.1.2
theorem row31_11 : Interval 31 60 11 1 (12027469212493201398929817600000) := rowsVerified.2.1.1.1.2.1.2.1
theorem row31_12 : Interval 31 60 12 1 (-794259918983222655241420800000) := rowsVerified.2.1.1.1.2.1.2.2
theorem row31_13 : Interval 31 60 13 1 (-835809611906841811668172800000) := rowsVerified.2.1.1.1.2.2.1.1
theorem row31_14 : Interval 31 60 14 1 (-736550260420030388187955200000) := rowsVerified.2.1.1.1.2.2.1.2
theorem row31_15 : Interval 31 60 15 1 (2545056237675284128176537600000) := rowsVerified.2.1.1.1.2.2.2.1
theorem row31_16 : Interval 31 60 16 1 (2780595978043350248010547200000) := rowsVerified.2.1.1.1.2.2.2.2.1
theorem row31_17 : Interval 31 60 17 1 (5984561718949544998207488000000) := rowsVerified.2.1.1.1.2.2.2.2.2
theorem row31_18 : Interval 31 60 18 1 (7125836330859403329876787200000) := rowsVerified.2.1.1.2.1.1.1.1
theorem row31_19 : Interval 31 60 19 1 (2545056237675284128176537600000) := rowsVerified.2.1.1.2.1.1.1.2
theorem row31_20 : Interval 31 60 20 1 (5513328067455472764557721600000) := rowsVerified.2.1.1.2.1.1.2.1
theorem row31_21 : Interval 31 60 21 1 (-810592438584181108978483200000) := rowsVerified.2.1.1.2.1.1.2.2
theorem row31_22 : Interval 31 60 22 1 (5525839041420343360094208000000) := rowsVerified.2.1.1.2.1.2.1.1
theorem row31_23 : Interval 31 60 23 1 (-21592881849770549361141350400000) := rowsVerified.2.1.1.2.1.2.1.2
theorem row31_24 : Interval 31 60 24 1 (-837935229007793147609088000000) := rowsVerified.2.1.1.2.1.2.2.1
theorem row31_25 : Interval 31 60 25 1 (-770526913949911632524083200000) := rowsVerified.2.1.1.2.1.2.2.2.1
theorem row31_26 : Interval 31 60 26 1 (2474127000749038205140992000000) := rowsVerified.2.1.1.2.1.2.2.2.2
theorem row31_27 : Interval 31 60 27 1 (-42032130671461797294243840000000) := rowsVerified.2.1.1.2.2.1.1.1
theorem row31_28 : Interval 31 60 28 1 (-794744199890657546128588800000) := rowsVerified.2.1.1.2.2.1.1.2
theorem row31_29 : Interval 31 60 29 1 (2424214682892094766107852800000) := rowsVerified.2.1.1.2.2.1.2.1
theorem row31_30 : Interval 31 60 30 1 (5872864322110078607110963200000) := rowsVerified.2.1.1.2.2.1.2.2
theorem row31_31 : Interval 31 60 31 1 (5984561718949544998207488000000) := rowsVerified.2.1.1.2.2.2.1.1
theorem row31_32 : Interval 31 60 32 1 (3289269676916031169757184000000) := rowsVerified.2.1.1.2.2.2.1.2
theorem row31_33 : Interval 31 60 33 1 (2424214682892094766107852800000) := rowsVerified.2.1.1.2.2.2.2.1
theorem row31_34 : Interval 31 60 34 1 (-373866601609639960510464000000) := rowsVerified.2.1.1.2.2.2.2.2.1
theorem row31_35 : Interval 31 60 35 1 (-18222628306533406193221632000000) := rowsVerified.2.1.1.2.2.2.2.2.2
theorem row43_0 : Interval 43 84 0 1 (57743029258018598819761658831831040) := rowsVerified.2.1.2.1.1.1.1.1
theorem row43_1 : Interval 43 84 1 1 (-9596353878694280920581379750625280) := rowsVerified.2.1.2.1.1.1.1.2
theorem row43_2 : Interval 43 84 2 1 (4957159850792892936857232636641280) := rowsVerified.2.1.2.1.1.1.2.1
theorem row43_3 : Interval 43 84 3 1 (3234431185919660037039297291878400) := rowsVerified.2.1.2.1.1.1.2.2
theorem row43_4 : Interval 43 84 4 1 (1434129421151731751118582432399360) := rowsVerified.2.1.2.1.1.2.1.1
theorem row43_5 : Interval 43 84 5 1 (-6851923644425076451104403960627200) := rowsVerified.2.1.2.1.1.2.1.2
theorem row43_6 : Interval 43 84 6 1 (2082625459375832836023415681843200) := rowsVerified.2.1.2.1.1.2.2.1
theorem row43_7 : Interval 43 84 7 1 (896396604842828438257836931153920) := rowsVerified.2.1.2.1.1.2.2.2.1
theorem row43_8 : Interval 43 84 8 1 (924503935235076583787006357667840) := rowsVerified.2.1.2.1.1.2.2.2.2
theorem row43_9 : Interval 43 84 9 1 (456440648312628772608489711206400) := rowsVerified.2.1.2.1.2.1.1.1
theorem row43_10 : Interval 43 84 10 1 (-367676393819704249830704205004800) := rowsVerified.2.1.2.1.2.1.1.2
theorem row43_11 : Interval 43 84 11 1 (193631790174037356982925273333760) := rowsVerified.2.1.2.1.2.1.2.1
theorem row43_12 : Interval 43 84 12 1 (-16146668010716759363319748362240) := rowsVerified.2.1.2.1.2.1.2.2
theorem row43_13 : Interval 43 84 13 1 (-16698566250698789983112449228800) := rowsVerified.2.1.2.1.2.2.1.1
theorem row43_14 : Interval 43 84 14 1 (-14364316605791623671147072061440) := rowsVerified.2.1.2.1.2.2.1.2
theorem row43_15 : Interval 43 84 15 1 (49652508959614760218238889492480) := rowsVerified.2.1.2.1.2.2.2.1
theorem row43_16 : Interval 43 84 16 1 (49072092198700472715546061701120) := rowsVerified.2.1.2.1.2.2.2.2.1
theorem row43_17 : Interval 43 84 17 1 (123924566510331802185413689344000) := rowsVerified.2.1.2.1.2.2.2.2.2
theorem row43_18 : Interval 43 84 18 1 (127110011421042729041553040343040) := rowsVerified.2.1.2.2.1.1.1.1
theorem row43_19 : Interval 43 84 19 1 (49647561162682209466577049354240) := rowsVerified.2.1.2.2.1.1.1.2
theorem row43_20 : Interval 43 84 20 1 (97068315585282470207218494996480) := rowsVerified.2.1.2.2.1.1.2.1
theorem row43_21 : Interval 43 84 21 1 (-16472625375985391506266060226560) := rowsVerified.2.1.2.2.1.1.2.2
theorem row43_22 : Interval 43 84 22 1 (109894974800898984760044630835200) := rowsVerified.2.1.2.2.1.2.1.1
theorem row43_23 : Interval 43 84 23 1 (-378816759571625403951406299217920) := rowsVerified.2.1.2.2.1.2.1.2
theorem row43_24 : Interval 43 84 24 1 (-16740093523259902805665225113600) := rowsVerified.2.1.2.2.1.2.2.1
theorem row43_25 : Interval 43 84 25 1 (-14839620913279531306483407912960) := rowsVerified.2.1.2.2.1.2.2.2.1
theorem row43_26 : Interval 43 84 26 1 (49157507755573317361391810641920) := rowsVerified.2.1.2.2.1.2.2.2.2
theorem row43_27 : Interval 43 84 27 1 (-746841408782356751315590604390400) := rowsVerified.2.1.2.2.2.1.1.1
theorem row43_28 : Interval 43 84 28 1 (-16179566207953483703660461424640) := rowsVerified.2.1.2.2.2.1.1.2
theorem row43_29 : Interval 43 84 29 1 (48070925089402660969865533194240) := rowsVerified.2.1.2.2.2.1.2.1
theorem row43_30 : Interval 43 84 30 1 (101933836382795215312561530470400) := rowsVerified.2.1.2.2.2.1.2.2
theorem row43_31 : Interval 43 84 31 1 (123924566510331802185413689344000) := rowsVerified.2.1.2.2.2.2.1.1
theorem row43_32 : Interval 43 84 32 1 (56976020281522681395058279710720) := rowsVerified.2.1.2.2.2.2.1.2
theorem row43_33 : Interval 43 84 33 1 (48073127193631481484266050682880) := rowsVerified.2.1.2.2.2.2.2.1
theorem row43_34 : Interval 43 84 34 1 (-7245723402986833958088348794880) := rowsVerified.2.1.2.2.2.2.2.2.1
theorem row43_35 : Interval 43 84 35 1 (-367676393819704249830704205004800) := rowsVerified.2.1.2.2.2.2.2.2.2
theorem row73_0 : Interval 73 36 0 1 (35742349835808202466610999459840) := rowsVerified.2.2.1.1.1.1.1.1
theorem row73_1 : Interval 73 36 1 1 (-5950477028520278088701926440960) := rowsVerified.2.2.1.1.1.1.1.2
theorem row73_2 : Interval 73 36 2 1 (3805889484728015538501011374080) := rowsVerified.2.2.1.1.1.1.2.1
theorem row73_3 : Interval 73 36 3 1 (1970259120151223997441245184000) := rowsVerified.2.2.1.1.1.1.2.2
theorem row73_4 : Interval 73 36 4 1 (919751405717359114856945418240) := rowsVerified.2.2.1.1.1.2.1.1
theorem row73_5 : Interval 73 36 5 1 (-6830946802155190222489638666240) := rowsVerified.2.2.1.1.1.2.1.2
theorem row73_6 : Interval 73 36 6 1 (13372765432638390881421298237440) := rowsVerified.2.2.1.1.1.2.2.1
theorem row73_7 : Interval 73 36 7 1 (1295575248194951419152952197120) := rowsVerified.2.2.1.1.1.2.2.2.1
theorem row73_8 : Interval 73 36 8 1 (1175151922981982679665171496960) := rowsVerified.2.2.1.1.1.2.2.2.2
theorem row73_9 : Interval 73 36 9 1 (622747759002187469447925596160) := rowsVerified.2.2.1.1.2.1.1.1
theorem row73_10 : Interval 73 36 10 1 (-372120043280482183827821690880) := rowsVerified.2.2.1.1.2.1.1.2
theorem row73_11 : Interval 73 36 11 1 (1242844247612649321269632696320) := rowsVerified.2.2.1.1.2.1.2.1
theorem row73_12 : Interval 73 36 12 1 (-23356323046329772102731694080) := rowsVerified.2.2.1.1.2.1.2.2
theorem row73_13 : Interval 73 36 13 1 (-20905002957746585648863641600) := rowsVerified.2.2.1.1.2.2.1.1
theorem row73_14 : Interval 73 36 14 1 (-20444349116933090694376980480) := rowsVerified.2.2.1.1.2.2.1.2
theorem row73_15 : Interval 73 36 15 1 (64201648105229739046773719040) := rowsVerified.2.2.1.1.2.2.2.1
theorem row73_16 : Interval 73 36 16 1 (75570199649628586805412495360) := rowsVerified.2.2.1.1.2.2.2.2.1
theorem row73_17 : Interval 73 36 17 1 (121916500853702094243779051520) := rowsVerified.2.2.1.1.2.2.2.2.2
theorem row73_18 : Interval 73 36 18 1 (813263928921101193233395875840) := rowsVerified.2.2.1.2.1.1.1.1
theorem row73_19 : Interval 73 36 19 1 (64201648105229739046773719040) := rowsVerified.2.2.1.2.1.1.1.2
theorem row73_20 : Interval 73 36 20 1 (154444078626854046030951874560) := rowsVerified.2.2.1.2.1.1.2.1
theorem row73_21 : Interval 73 36 21 1 (-22259358165074741798035783680) := rowsVerified.2.2.1.2.1.1.2.2
theorem row73_22 : Interval 73 36 22 1 (109571635160473830371308339200) := rowsVerified.2.2.1.2.1.2.1.1
theorem row73_23 : Interval 73 36 23 1 (-2437419257353733168802299904000) := rowsVerified.2.2.1.2.1.2.1.2
theorem row73_24 : Interval 73 36 24 1 (-21051128135736060148375879680) := rowsVerified.2.2.1.2.1.2.2.1
theorem row73_25 : Interval 73 36 25 1 (-18598376324709935624780513280) := rowsVerified.2.2.1.2.1.2.2.2.1
theorem row73_26 : Interval 73 36 26 1 (67529583246591733079652433920) := rowsVerified.2.2.1.2.1.2.2.2.2
theorem row73_27 : Interval 73 36 27 1 (-829285355265860485450385326080) := rowsVerified.2.2.1.2.2.1.1.1
theorem row73_28 : Interval 73 36 28 1 (-23290068911618030838963240960) := rowsVerified.2.2.1.2.2.1.1.2
theorem row73_29 : Interval 73 36 29 1 (70335249494428776833294008320) := rowsVerified.2.2.1.2.2.1.2.1
theorem row73_30 : Interval 73 36 30 1 (144114736751990433350858833920) := rowsVerified.2.2.1.2.2.1.2.2
theorem row73_31 : Interval 73 36 31 1 (122619204341189331113906012160) := rowsVerified.2.2.1.2.2.2.1.1
theorem row73_32 : Interval 73 36 32 1 (365512466140639347423471206400) := rowsVerified.2.2.1.2.2.2.1.2
theorem row73_33 : Interval 73 36 33 1 (70335249494428776833294008320) := rowsVerified.2.2.1.2.2.2.2.1
theorem row73_34 : Interval 73 36 34 1 (-9950466280772782052773724160) := rowsVerified.2.2.1.2.2.2.2.2.1
theorem row73_35 : Interval 73 36 35 1 (-372120043280482183827821690880) := rowsVerified.2.2.1.2.2.2.2.2.2
theorem row127_0 : Interval 127 84 0 1 (145527120088488655826469501492264960) := rowsVerified.2.2.2.1.1.1.1.1
theorem row127_1 : Interval 127 84 1 1 (-24330281043565932740483579495055360) := rowsVerified.2.2.2.1.1.1.1.2
theorem row127_2 : Interval 127 84 2 1 (13792360927834014737461437089710080) := rowsVerified.2.2.2.1.1.1.2.1
theorem row127_3 : Interval 127 84 3 1 (8080120677587763466575037731962880) := rowsVerified.2.2.2.1.1.1.2.2
theorem row127_4 : Interval 127 84 4 1 (3651148861471733815892603295498240) := rowsVerified.2.2.2.1.1.2.1.1
theorem row127_5 : Interval 127 84 5 1 (-17268590301762407918998538472652800) := rowsVerified.2.2.2.1.1.2.1.2
theorem row127_6 : Interval 127 84 6 1 (5826040859086914570588241778442240) := rowsVerified.2.2.2.1.1.2.2.1
theorem row127_7 : Interval 127 84 7 1 (2282855145205041136605034331504640) := rowsVerified.2.2.2.1.1.2.2.2.1
theorem row127_8 : Interval 127 84 8 1 (2385567160754108169498918157025280) := rowsVerified.2.2.2.1.1.2.2.2.2
theorem row127_9 : Interval 127 84 9 1 (1163430544974664706145119234949120) := rowsVerified.2.2.2.1.2.1.1.1
theorem row127_10 : Interval 127 84 10 1 (-932194675998694741014696532377600) := rowsVerified.2.2.2.1.2.1.1.2
theorem row127_11 : Interval 127 84 11 1 (582133879041814487027809171537920) := rowsVerified.2.2.2.1.2.1.2.1
theorem row127_12 : Interval 127 84 12 1 (-40784863977016432424755742638080) := rowsVerified.2.2.2.1.2.1.2.2
theorem row127_13 : Interval 127 84 13 1 (-42740185014424439254765786890240) := rowsVerified.2.2.2.1.2.2.1.1
theorem row127_14 : Interval 127 84 14 1 (-37022086817897054375869132308480) := rowsVerified.2.2.2.1.2.2.1.2
theorem row127_15 : Interval 127 84 15 1 (128840133240875884279598961131520) := rowsVerified.2.2.2.1.2.2.2.1
theorem row127_16 : Interval 127 84 16 1 (137134620307951557009760006963200) := rowsVerified.2.2.2.1.2.2.2.2.1
theorem row127_17 : Interval 127 84 17 1 (309583167723669098336208342220800) := rowsVerified.2.2.2.1.2.2.2.2.2
theorem row127_18 : Interval 127 84 18 1 (353270836097306418894444114739200) := rowsVerified.2.2.2.2.1.1.1.1
theorem row127_19 : Interval 127 84 19 1 (128840133240875884279598961131520) := rowsVerified.2.2.2.2.1.1.1.2
theorem row127_20 : Interval 127 84 20 1 (271495629336513810401076487127040) := rowsVerified.2.2.2.2.1.1.2.1
theorem row127_21 : Interval 127 84 21 1 (-41700497388791901359397257871360) := rowsVerified.2.2.2.2.1.1.2.2
theorem row127_22 : Interval 127 84 22 1 (279781521951856997386406382796800) := rowsVerified.2.2.2.2.1.2.1.1
theorem row127_23 : Interval 127 84 23 1 (-1063463645609538859267766416834560) := rowsVerified.2.2.2.2.1.2.1.2
theorem row127_24 : Interval 127 84 24 1 (-42864959071244164851787848744960) := rowsVerified.2.2.2.2.1.2.2.1
theorem row127_25 : Interval 127 84 25 1 (-38630086389670631591606778593280) := rowsVerified.2.2.2.2.1.2.2.2.1
theorem row127_26 : Interval 127 84 26 1 (126107384793480371481015452958720) := rowsVerified.2.2.2.2.1.2.2.2.2
theorem row127_27 : Interval 127 84 27 1 (-2077945149202864743873662838374400) := rowsVerified.2.2.2.2.2.1.1.1
theorem row127_28 : Interval 127 84 28 1 (-40832329493385918295394054307840) := rowsVerified.2.2.2.2.2.1.1.2
theorem row127_29 : Interval 127 84 29 1 (123198208801354565710580243496960) := rowsVerified.2.2.2.2.2.1.2.1
theorem row127_30 : Interval 127 84 30 1 (288479095459752164725739602575360) := rowsVerified.2.2.2.2.2.1.2.2
theorem row127_31 : Interval 127 84 31 1 (309583167723669098336208342220800) := rowsVerified.2.2.2.2.2.2.1.1
theorem row127_32 : Interval 127 84 32 1 (160703367049164494746519024435200) := rowsVerified.2.2.2.2.2.2.1.2
theorem row127_33 : Interval 127 84 33 1 (123198208801354565710580243496960) := rowsVerified.2.2.2.2.2.2.2.1
theorem row127_34 : Interval 127 84 34 1 (-18766309489155230749560385044480) := rowsVerified.2.2.2.2.2.2.2.2.1
theorem row127_35 : Interval 127 84 35 1 (-932194675998694741014696532377600) := rowsVerified.2.2.2.2.2.2.2.2.2

end
end Linnik2.Meranti
