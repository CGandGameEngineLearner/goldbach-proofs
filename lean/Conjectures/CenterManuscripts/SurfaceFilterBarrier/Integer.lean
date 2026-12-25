import Mathlib

namespace SFB
noncomputable section

namespace PR
open Primrec
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {x y : α → ℕ} {f g : α → ℤ}

lemma add (hx : Primrec x) (hy : Primrec y) : Primrec fun a => x a + y a := nat_add.comp hx hy
lemma mul (hx : Primrec x) (hy : Primrec y) : Primrec fun a => x a * y a := nat_mul.comp hx hy

lemma power {R : Type} [Monoid R] [Primcodable R] (hm : Primrec₂ ((· * ·) : R → R → R))
    {u : α → R} (hu : Primrec u) (hx : Primrec x) : Primrec fun a => u a ^ x a := by
  have h := nat_rec' (h:=fun a r => r.2 * u a) hx (Primrec.const (1:R))
    (to₂ (hm.comp (snd.comp snd) (hu.comp fst)))
  apply h.of_eq
  intro a
  generalize x a = n
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,ih]

lemma pow (hx : Primrec x) (hy : Primrec y) : Primrec fun a => x a ^ y a := power nat_mul hx hy
lemma fact (hx : Primrec x) : Primrec fun a => (x a).factorial := by
  have h := nat_rec₁ (f:=fun i r => (i+1)*r) 1 (to₂ (mul (add fst (const 1)) snd))
  refine (h.comp hx).of_eq ?_
  intro a
  generalize x a = n
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.factorial_succ,ih]

lemma enc_nat (i : ℕ) : Encodable.encode (i:ℤ) = 2*i := by
  change Equiv.intEquivNat (i:ℤ) = _
  simp [Equiv.intEquivNat,Equiv.intEquivNatSumNat]
  rfl
lemma enc_neg (i : ℕ) : Encodable.encode (Int.negSucc i) = 2*i+1 := by
  change Equiv.intEquivNat (Int.negSucc i) = _
  simp [Equiv.intEquivNat,Equiv.intEquivNatSumNat]

lemma pos (hf : Primrec f) : Primrec fun a => (f a).toNat := by
  have h := Primrec.encode.comp hf
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp h (const 2)) (const 0))
    (nat_div.comp h (const 2)) (const 0)).of_eq ?_
  intro a
  cases f a with
  | ofNat i => rw [Int.ofNat_eq_natCast,enc_nat];split <;> omega
  | negSucc i => rw [enc_neg];split <;> omega

lemma neg (hf : Primrec f) : Primrec fun a => (-(f a)).toNat := by
  have h := Primrec.encode.comp hf
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp h (const 2)) (const 0))
    (const 0) (add (nat_div.comp h (const 2)) (const 1))).of_eq ?_
  intro a
  cases f a with
  | ofNat i => rw [Int.ofNat_eq_natCast,enc_nat];split <;> omega
  | negSucc i => rw [enc_neg];split <;> omega

lemma abs (hf : Primrec f) : Primrec fun a => (f a).natAbs :=
  ((add (pos hf) (neg hf))).of_eq fun a => by omega
lemma cast (hx : Primrec x) : Primrec fun a => (x a:ℤ) :=
  Primrec.encode_iff.mp ((mul (const 2) hx).of_eq fun _ => (enc_nat _).symm)
lemma minus (hx : Primrec x) : Primrec fun a => Int.negSucc (x a) :=
  Primrec.encode_iff.mp ((add (mul (const 2) hx) (const 1)).of_eq fun _ => (enc_neg _).symm)
lemma diff (hx : Primrec x) (hy : Primrec y) : Primrec fun a => (x a:ℤ)-(y a:ℤ) := by
  refine (Primrec.ite (nat_le.comp hy hx) (cast (nat_sub.comp hx hy))
    (minus (nat_sub.comp hy (add hx (const 1))))).of_eq ?_
  intro a;split <;> omega
lemma parts (i : ℤ) : (i.toNat:ℤ)-((-i).toNat:ℤ)=i := by omega
lemma plus (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  (diff (add (pos hf) (pos hg)) (add (neg hf) (neg hg))).of_eq fun a => by omega
lemma sub (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  (diff (add (pos hf) (neg hg)) (add (neg hf) (pos hg))).of_eq fun a => by omega
lemma times (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a := by
  refine (diff (add (mul (pos hf) (pos hg)) (mul (neg hf) (neg hg)))
    (add (mul (pos hf) (neg hg)) (mul (neg hf) (pos hg)))).of_eq ?_
  intro a
  push_cast
  calc
    _ = ((f a).toNat - ((-(f a)).toNat:ℤ)) * ((g a).toNat - ((-(g a)).toNat:ℤ)) := by ring
    _ = _ := by rw [parts,parts]
lemma ipow (hf : Primrec f) (hx : Primrec x) : Primrec fun a => f a ^ x a :=
  power (to₂ (times fst snd)) hf hx

lemma divN (hf : Primrec f) (hx : Primrec x) : Primrec fun a => f a / (x a:ℤ) := by
  refine (Primrec.ite (Primrec.eq.comp hx (const 0)) (const (0:ℤ))
    (Primrec.ite (Primrec.eq.comp (neg hf) (const 0)) (cast (nat_div.comp (pos hf) hx))
      (minus (nat_div.comp (nat_sub.comp (neg hf) (const 1)) hx)))).of_eq ?_
  intro a
  cases x a with
  | zero => simp
  | succ j =>
    cases f a with
    | ofNat i => simp [Int.natCast_ediv]
    | negSucc i => simp; exact Int.negSucc_ediv_ofNat_succ.symm
lemma div (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a / g a := by
  refine (sub (divN hf (pos hg)) (divN hf (neg hg))).of_eq ?_
  intro a
  cases g a with
  | ofNat i => simp
  | negSucc i => simp [Int.negSucc_eq];rw [← neg_add_rev,Int.ediv_neg]

end PR

end
end SFB
