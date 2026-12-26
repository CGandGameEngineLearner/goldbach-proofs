import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part078
import Conjectures.Erdos.P388.Part079
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FinCases

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.RealizeDigits
section FileRealizeDigits
section
noncomputable section

namespace Consecutive.Realize

variable {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]

def read (θ : R) (u : Fin n → R) : R := ∑ i, u i * θ ^ i.val

theorem read_cons (θ a : R) (u : Fin n → R) :
    read θ (Fin.cons a u) = a + θ * read θ u := by
  simp [read, Fin.sum_univ_succ, pow_succ', Finset.mul_sum, mul_left_comm]

theorem map_read (f : R →+* S) (θ : R) (u : Fin n → R) :
    f (read θ u) = read (f θ) (fun i => f (u i)) := by
  simp only [read, map_sum, map_mul, map_pow]

private theorem exists_nat_digits {θ a : ℕ} (hθ : 0 < θ) (ha : a < θ ^ n) :
    ∃ u : Fin n → ℕ, read θ u = a ∧ ∀ i, u i < θ := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at ha
    exact ⟨Fin.elim0, by simp [read, show a = 0 by omega], fun i => Fin.elim0 i⟩
  | succ n ih =>
    have hq : a / θ < θ ^ n := by
      rw [Nat.div_lt_iff_lt_mul hθ, ← pow_succ]
      exact ha
    obtain ⟨u, hu, hb⟩ := ih hq
    refine ⟨Fin.cons (a % θ) u, ?_, ?_⟩
    · rw [read_cons, hu, Nat.mod_add_div]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using Nat.mod_lt a hθ
      | succ i => simpa using hb i

theorem exists_digits {θ : ℕ} {a : ℤ} (hθ : 0 < θ) (ha : a.natAbs < θ ^ n) :
    ∃ u : Fin n → ℤ, read (θ : ℤ) u = a ∧ ∀ i, (u i).natAbs < θ := by
  obtain ⟨u, hu, hb⟩ := exists_nat_digits hθ ha
  have hu' : read (θ : ℤ) (fun i => (u i : ℤ)) = a.natAbs := by
    simpa only [read, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → ℤ) hu
  rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with hp | hm
  · exact ⟨fun i => u i, hu'.trans hp.symm, fun i => by simpa using hb i⟩
  · refine ⟨fun i => -(u i : ℤ), ?_, fun i => by simpa using hb i⟩
    simp only [read, neg_mul, Finset.sum_neg_distrib]
    exact (congrArg Neg.neg hu').trans hm.symm

section Correction

variable {A B : Type*} [CommRing A] [CommRing B]

def correct (θ v : A) (u : Fin n → A) (i : Fin n) :=
  u i + if i.val = 0 then v - read θ u else 0

theorem read_correct (hn : 0 < n) (θ v : A) (u : Fin n → A) :
    read θ (correct θ v u) = v := by
  let j : Fin n := ⟨0, hn⟩
  have hj (i : Fin n) : i.val = 0 ↔ i = j := by rw [Fin.ext_iff]
  unfold read correct
  simp only [add_mul, Finset.sum_add_distrib, hj, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, j, pow_zero, mul_one]
  exact add_sub_cancel _ _

theorem map_correct {f : A →+* B} {θ v : A} {u : Fin n → A}
    (h : f v = read (f θ) (fun i => f (u i))) (i : Fin n) :
    f (correct θ v u i) = f (u i) := by
  unfold correct
  split
  · simp only [map_add, map_sub, map_read, h, sub_self, add_zero]
  · rw [add_zero]

open MvPolynomial

theorem eval_digits {σ : Type*} (z : σ → A) (θ : σ) (u : Fin n → σ) :
    eval₂ (Int.castRingHom A) z (Detect.digits θ u) = read (z θ) (fun i => z (u i)) := by
  simp [Detect.digits, read, eval₂_sum, eval₂_mul, eval₂_pow]

end Correction

end Consecutive.Realize
end
end
end FileRealizeDigits

-- Runs.RealizeSchema
section FileRealizeSchema
section
noncomputable section

namespace Consecutive.Realize

open Consecutive.WittGrid

abbrev Cell (L J : ℕ) := Fin (L + 1) × Fin (J + 1)

inductive Entry (L J : ℕ)
  | Y | D | R | S
  | rem (i : Cell L J)
  | quo (i : Cell L J)
  deriving DecidableEq, Fintype

variable {L J : ℕ}

inductive Slot (len : Entry L J → ℕ)
  | x | unit | radix
  | digit (e : Entry L J) (i : Fin (len e))
  deriving DecidableEq, Fintype

variable {len : Entry L J → ℕ} {R S : Type} [CommRing R] [CommRing S]

def six (x u : R) (v : Entry L J → R) : Six → R
  | .five (.coord false) => x
  | .five (.coord true) => v .Y
  | .five .common => v .D
  | .five (.aux false) => v .R
  | .five (.aux true) => v .S
  | .unit => u

def unpack (z : Slot len → R) (e : Entry L J) :=
  read (z .radix) (fun i => z (.digit e i))

def decode (z : Slot len → R) : Six → R := six (z .x) (z .unit) (unpack z)

section Polynomials

open MvPolynomial

def digitPoly (len : Entry L J → ℕ) (e : Entry L J) : MvPolynomial (Slot len) ℤ :=
  Detect.digits .radix (.digit e)

def Q (len : Entry L J → ℕ) : Six → MvPolynomial (Slot len) ℤ :=
  six (X .x) (X .unit) (digitPoly len)

theorem eval_digitPoly (z : Slot len → R) (e : Entry L J) :
    eval₂ (Int.castRingHom R) z (digitPoly len e) = unpack z e :=
  eval_digits z _ _

theorem eval_Q (z : Slot len → R) (j : Six) :
    eval₂ (Int.castRingHom R) z (Q len j) = decode z j := by
  cases j with
  | unit => exact eval₂_X _ _ _
  | five j =>
    cases j with
    | coord i =>
      cases i
      · exact eval₂_X _ _ _
      · exact eval_digitPoly z .Y
    | common => exact eval_digitPoly z .D
    | aux i =>
      cases i
      · exact eval_digitPoly z .R
      · exact eval_digitPoly z .S

end Polynomials

structure Equations (k l b n m B₀ Bx Bθ : ℕ) (w : Six → R) (θ : R)
    (r q : Cell L J → R) (tx : R) (A : Cell L J → R) : Prop where
  centerX : w .unit * B₀ * block (WittGrid.inner k) (w (.five (.coord false))) =
    w (.five .common) * ((4*k+1).factorial * w (.five (.aux false)))
  centerY : w .unit * block (positive l) (w (.five (.coord true))) =
    w (.five .common) * w (.five (.aux true))
  tX : n.factorial * tx =
    B₀ * (ascPochhammer R n).eval (w (.five (.coord false)) + 1)
  blockX : ∀ i : Cell L J, (i.1.val * Bx).factorial * A i =
    (if i.1.val * Bx = 0 then 1 else (B₀ : R)) *
      (ascPochhammer R (i.1.val * Bx)).eval (w (.five (.coord false)))
  table : ∀ i : Cell L J, w (.five .common) ^ b * A i * θ ^ (i.2.val * Bθ) =
    r i + (tx * w (.five (.coord true)) ^ m) * q i

end Consecutive.Realize
end
end
end FileRealizeSchema

-- Runs.RealizeMap
section FileRealizeMap
section
noncomputable section

namespace Consecutive.Realize

open Consecutive.WittGrid

variable {L J k l b n m B₀ Bx Bθ : ℕ}
  {len : Entry L J → ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem map_block (f : R →+* S) (I : Finset ℤ) (x : R) :
    f (block I x) = block I (f x) := by
  simp only [block, map_prod, map_add, map_intCast]

theorem map_rising (f : R →+* S) (j : ℕ) (x : R) :
    f ((ascPochhammer R j).eval x) = (ascPochhammer S j).eval (f x) := by
  rw [← Polynomial.eval_map_apply, ascPochhammer_map]

theorem Equations.map {z : Six → R} {θ tx : R} {r q A : Cell L J → R}
    (h : Equations k l b n m B₀ Bx Bθ z θ r q tx A) (f : R →+* S) :
    Equations k l b n m B₀ Bx Bθ (f ∘ z) (f θ) (f ∘ r) (f ∘ q) (f tx) (f ∘ A) := by
  constructor
  · simpa only [Function.comp_apply, map_mul, map_natCast, map_block] using congrArg f h.centerX
  · simpa only [Function.comp_apply, map_mul, map_block] using congrArg f h.centerY
  · simpa only [Function.comp_apply, map_mul, map_natCast, map_rising, map_add, map_one]
      using congrArg f h.tX
  · intro i
    simpa only [Function.comp_apply, map_mul, map_natCast, map_rising, apply_ite f, map_one]
      using congrArg f (h.blockX i)
  · intro i
    simpa only [Function.comp_apply, map_mul, map_pow, map_add] using congrArg f (h.table i)

theorem map_unpack (f : R →+* S) (z : Slot len → R) (e : Entry L J) :
    f (unpack z e) = unpack (f ∘ z) e := map_read _ _ _

theorem map_six (f : R →+* S) (x u : R) (v : Entry L J → R) :
    f ∘ six x u v = six (f x) (f u) (f ∘ v) := by
  funext i
  cases i with
  | unit => rfl
  | five i =>
    cases i with
    | coord j => cases j <;> rfl
    | common => rfl
    | aux j => cases j <;> rfl

theorem map_decode (f : R →+* S) (z : Slot len → R) :
    f ∘ decode z = decode (f ∘ z) := by
  unfold decode
  rw [map_six]
  exact congrArg (six _ _) (funext (map_unpack f z))

def Encoded (k l b n m B₀ Bx Bθ : ℕ) (z : Slot len → R) : Prop :=
  ∃ (tx : R) (A : Cell L J → R),
    Equations k l b n m B₀ Bx Bθ (decode z) (z .radix)
      (fun i => unpack z (.rem i)) (fun i => unpack z (.quo i)) tx A

theorem Encoded.map {z : Slot len → R} (h : Encoded k l b n m B₀ Bx Bθ z) (f : R →+* S) :
    Encoded k l b n m B₀ Bx Bθ (f ∘ z) := by
  obtain ⟨tx, A, he⟩ := h
  have hm := he.map f
  rw [map_decode] at hm
  refine ⟨f tx, f ∘ A, ?_⟩
  simpa only [Function.comp_def, map_unpack] using hm

def pack (x u θ : R) (w : ∀ e, Fin (len e) → R) : Slot len → R
  | .x => x
  | .unit => u
  | .radix => θ
  | .digit e i => w e i

theorem unpack_pack {x u θ : R} {w : ∀ e, Fin (len e) → R}
    {v : Entry L J → R} (h : ∀ e, read θ (w e) = v e) :
    unpack (pack x u θ w) = v := funext h

theorem encoded_pack {x u θ tx : R} {A : Cell L J → R}
    {w : ∀ e, Fin (len e) → R} {v : Entry L J → R}
    (hw : ∀ e, read θ (w e) = v e)
    (he : Equations k l b n m B₀ Bx Bθ (six x u v) θ
      (fun i => v (.rem i)) (fun i => v (.quo i)) tx A) :
    Encoded k l b n m B₀ Bx Bθ (pack x u θ w) := by
  refine ⟨tx, A, ?_⟩
  rw [decode, unpack_pack hw]
  exact he

end Consecutive.Realize
end
end
end FileRealizeMap

-- Runs.RealizeTarget
section FileRealizeTarget
section
noncomputable section

namespace Consecutive.Realize

open Consecutive.WittGrid
open Consecutive.Detect
open Consecutive.Ratio (P)

structure Params where
  x : ℕ
  y : ℕ
  k : ℕ
  l : ℕ
  b₀ : ℕ
  B₀ : ℕ
  b : ℕ
  n : ℕ
  m : ℕ
  Bx : ℕ
  Bθ : ℕ
  θ : ℕ

structure Admissible (p : Params) : Prop where
  large : 3 * p.k + 1 ≤ p.x
  divides : binom p.x p.k ∣ p.b₀ * P p.y p.l
  y : 0 < p.y
  n : 0 < p.n
  clearing : 0 < p.B₀
  radix : 0 < p.θ

variable {L J : ℕ} {len : Entry L J → ℕ} {p : Params} {u : ℤ}

namespace Params

variable (p : Params)

def X₀ (u : ℤ) := ((p.x : ℤ) + u).toNat

def D := centerDiv p.x p.k p.b₀

def centers (u : ℤ) := center p.x p.y p.k p.l p.b₀ p.B₀ (p.X₀ u)

def tx (u : ℤ) := p.B₀ * binom (p.X₀ u) p.n

def t₀ (u : ℤ) := p.tx u * p.y ^ p.m

def part (u : ℤ) (i : Cell L J) :=
  if i.1.val * p.Bx = 0 then 1 else p.B₀ * binom (p.X₀ u - 1) (i.1.val * p.Bx)

def dividend (u : ℤ) (i : Cell L J) :=
  p.D ^ p.b * binomEntry p.B₀ p.Bx p.Bθ (p.X₀ u) p.θ i

def entries (u : ℤ) : Entry L J → ℕ
  | .Y => p.y
  | .D => p.D
  | .R => p.centers u (.five (.aux false))
  | .S => p.centers u (.five (.aux true))
  | .rem i => p.dividend u i % p.t₀ u
  | .quo i => p.dividend u i / p.t₀ u

theorem D_pos : 0 < p.D := strip_pos (binom_pos _ _) _

theorem table (u : ℤ) (i : Cell L J) :
    p.D ^ p.b * p.part u i * p.θ ^ (i.2.val * p.Bθ) =
      p.entries u (.rem i) + p.t₀ u * p.entries u (.quo i) := by
  rw [entries, entries, Nat.mod_add_div, mul_assoc]
  rfl

end Params

namespace Admissible

theorem offset_bounds (h : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    p.X₀ u ≤ p.x + p.k ∧ p.x ≤ p.X₀ u + p.k ∧
    2 * p.k + 1 ≤ p.X₀ u ∧ (p.X₀ u : ℤ) = p.x + u := by
  have hl := h.large
  rw [abs_le] at hu
  unfold Params.X₀
  omega

theorem t₀_pos (h : Admissible p) (u : ℤ) : 0 < p.t₀ u :=
  Nat.mul_pos (Nat.mul_pos h.clearing (binom_pos _ _)) (Nat.pow_pos h.y)

theorem rem_lt (h : Admissible p) (u : ℤ) (i : Cell L J) :
    p.entries u (.rem i) < p.t₀ u := Nat.mod_lt _ (h.t₀_pos u)

theorem center (h : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    p.D * p.entries u (.R (L := L) (J := J)) =
      centerUnit p.k * (p.B₀ * binom (p.X₀ u - (2*p.k+1)) (4*p.k+1)) ∧
    p.D * p.entries u (.S (L := L) (J := J)) = centerUnit p.k * P p.y p.l := by
  obtain ⟨h₁, h₂, h₃, _⟩ := h.offset_bounds hu
  exact center_eqs h₁ h₂ h₃ h.divides _

theorem int_normal (n B x : ℕ) :
    (n.factorial : ℤ) * ↑(B * binom x n) =
      (B : ℤ) * (ascPochhammer ℤ n).eval ((x : ℤ) + 1) := by
  rw [← Nat.cast_add_one, ascPochhammer_nat_eq_natCast_ascFactorial, ← factorial_mul_binom,
    Nat.cast_mul, Nat.cast_mul, mul_left_comm]

theorem equations (h : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    Equations p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ
      (fun j => (p.centers u j : ℤ)) (p.θ : ℤ)
      (fun i : Cell L J => ↑(p.entries u (.rem i))) (fun i => ↑(p.entries u (.quo i)))
      (p.tx u : ℤ) (fun i => ↑(p.part u i)) := by
  obtain ⟨h₁, h₂, h₃, _⟩ := h.offset_bounds hu
  obtain ⟨hR, hS⟩ := center_eqs h₁ h₂ h₃ h.divides p.B₀
  constructor
  · unfold Params.centers
    rw [center_unit, center_X, center_common, inner_cast ℤ h₃,
      mul_left_comm (↑(centerDiv p.x p.k p.b₀) : ℤ), ← Nat.cast_mul (centerDiv p.x p.k p.b₀),
      hR, Nat.cast_mul, Nat.cast_mul]
    ring
  · unfold Params.centers
    rw [center_unit, center_Y, center_common, positive_cast, ← Nat.cast_mul, ← Nat.cast_mul, hS]
  · exact int_normal _ _ _
  · intro i
    unfold Params.centers Params.part
    rw [center_X]
    by_cases hz : i.1.val * p.Bx = 0
    · simp [hz]
    rw [ite_eq_right hz, ite_eq_right hz, int_normal,
      ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p.X₀ u)]
  · intro i
    have ht := congrArg (Nat.cast : ℕ → ℤ) (p.table u i)
    rw [Params.t₀] at ht
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at ht
    exact ht

end Admissible

structure Target (p : Params) (u : ℤ) (z : Slot len → ℤ) : Prop where
  x : z .x = p.X₀ u
  unit : z .unit = centerUnit p.k
  radix : z .radix = p.θ
  values : ∀ e, unpack z e = p.entries u e
  small : ∀ e i, (z (.digit e i)).natAbs < p.θ

theorem exists_target (hθ : 0 < p.θ) (hs : ∀ e, p.entries u e < p.θ ^ len e) :
    ∃ z : Slot len → ℤ, Target p u z := by
  have hd (e : Entry L J) : ∃ w : Fin (len e) → ℤ, read (p.θ : ℤ) w = (p.entries u e : ℤ) ∧
      ∀ i, (w i).natAbs < p.θ := by
    apply exists_digits hθ
    rw [Int.natAbs_natCast]
    exact hs e
  choose w hw hb using hd
  exact ⟨pack (p.X₀ u : ℤ) (centerUnit p.k : ℤ) p.θ w, rfl, rfl, rfl, hw, hb⟩

namespace Target

variable {z : Slot len → ℤ}

theorem decode_eq (h : Target p u z) :
    decode z = fun i => (p.centers u i : ℤ) := by
  rw [decode, h.x, h.unit, funext h.values]
  funext i
  cases i with
  | unit => rfl
  | five i =>
    cases i with
    | coord j => cases j <;> rfl
    | common => rfl
    | aux j => cases j <;> rfl

theorem encoded (h : Target p u z) (hp : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    Encoded p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ z := by
  unfold Encoded
  rw [h.decode_eq, h.radix, funext h.values]
  exact ⟨_, _, hp.equations hu⟩

theorem x_eq (h : Target p u z) (hp : Admissible p) (hu : |u| ≤ (p.k : ℤ)) :
    z .x = p.x + u :=
  h.x.trans (hp.offset_bounds hu).2.2.2

theorem unit_pos (h : Target p u z) : 0 < z .unit := by
  rw [h.unit]
  exact_mod_cast Nat.pow_pos (Nat.lcmUpto_pos (4 * p.k + 1)) (n := 2)

theorem unit_ne_zero (h : Target p u z) {K : Type} [Field K] {q : ℕ} [CharP K q]
    (hq : centerUnit p.k < q) : (z .unit : K) ≠ 0 := by
  rw [h.unit, Int.cast_natCast, Ne, CharP.cast_eq_zero_iff]
  exact fun hd => hq.not_ge (Nat.le_of_dvd (Nat.pow_pos (Nat.lcmUpto_pos _)) hd)

end Target

end Consecutive.Realize
end
end
end FileRealizeTarget

-- Runs.RealizeIntegral
section FileRealizeIntegral
section
noncomputable section

namespace Consecutive.Realize

variable {L J : ℕ} {len : Entry L J → ℕ}
  {R : Type} [CommRing R] {p : Params} {u : ℤ} {z : Slot len → ℤ}

structure Realized (p : Params) (x : Slot len → R) (μ : R) : Prop where
  unit : x .unit ≠ 0
  eqs : Encoded p.k p.l p.b p.n p.m p.B₀ p.Bx p.Bθ x
  scale : μ ≠ 0

theorem Target.realized (h : Target p u z) (hp : Admissible p) (hu : |u| ≤ (p.k : ℤ))
    (R : Type) [CommRing R] [CharZero R] : Realized p (Int.castRingHom R ∘ z) 1 :=
  ⟨Int.cast_ne_zero.mpr h.unit_pos.ne', (h.encoded hp hu).map _, one_ne_zero⟩

end Consecutive.Realize
end
end
end FileRealizeIntegral

-- Runs.RealizeCard
section FileRealizeCard
section
namespace Consecutive.Realize

variable {L J T : ℕ} {len : Entry L J → ℕ}

def entryEquiv (L J : ℕ) : Entry L J ≃ Fin 4 ⊕ Bool × Cell L J where
  toFun
    | .Y => .inl 0
    | .D => .inl 1
    | .R => .inl 2
    | .S => .inl 3
    | .rem i => .inr (false, i)
    | .quo i => .inr (true, i)
  invFun
    | .inl i => ![Entry.Y, Entry.D, Entry.R, Entry.S] i
    | .inr (false, i) => .rem i
    | .inr (true, i) => .quo i
  left_inv e := by cases e <;> rfl
  right_inv j := by
    rcases j with i | ⟨b, i⟩
    · fin_cases i <;> rfl
    · cases b <;> rfl

def slotEquiv (len : Entry L J → ℕ) :
    Slot len ≃ Fin 3 ⊕ (Σ e, Fin (len e)) where
  toFun
    | .x => .inl 0
    | .unit => .inl 1
    | .radix => .inl 2
    | .digit e i => .inr ⟨e, i⟩
  invFun
    | .inl i => ![Slot.x, Slot.unit, Slot.radix] i
    | .inr ⟨e, i⟩ => .digit e i
  left_inv j := by cases j <;> rfl
  right_inv j := by
    rcases j with i | ⟨e, i⟩
    · fin_cases i <;> rfl
    · rfl

theorem entry_card (L J : ℕ) :
    Fintype.card (Entry L J) = 4 + 2 * ((L+1)*(J+1)) := by
  rw [Fintype.card_congr (entryEquiv L J)]
  simp [Cell]

theorem slot_card (len : Entry L J → ℕ) :
    Fintype.card (Slot len) = 3 + ∑ e, len e := by
  rw [Fintype.card_congr (slotEquiv len)]
  simp

theorem slot_card_le (hlen : ∀ e, len e ≤ T) :
    Fintype.card (Slot len) ≤ 3 + (4 + 2 * ((L+1)*(J+1))) * T := by
  rw [slot_card, ← entry_card, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun e _ => hlen e) _

end Consecutive.Realize
end
end FileRealizeCard
