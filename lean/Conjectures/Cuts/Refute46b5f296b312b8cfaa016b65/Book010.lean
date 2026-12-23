import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book006
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book007
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Logic.Equiv.Fintype
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α R : Type*} [CommRing R]

def contract (f : α → R) (P : List α → R) : List α → R
  | [] => 0
  | x :: xs => f x * P xs - contract f (fun ys => P (x :: ys)) xs

@[simp] theorem contract_nil (f : α → R) (P : List α → R) : contract f P [] = 0 := rfl

theorem contract_cons (f : α → R) (P : List α → R) (x : α) (xs : List α) :
    contract f P (x :: xs) = f x * P xs - contract f (fun ys => P (x :: ys)) xs := rfl

theorem contract_congr {P Q : List α → R} (f : α → R) (xs : List α)
    (h : ∀ ys : List α, ys.length + 1 = xs.length → P ys = Q ys) :
    contract f P xs = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    rw [contract_cons, contract_cons, h xs rfl]
    congr 1
    apply ih
    intro ys hy
    exact h _ (by simp [hy])

private def wickAux (k : α → α → R) : ℕ → List α → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | n + 1, x :: xs => contract (k x) (wickAux k n) xs

def wick (k : α → α → R) (xs : List α) : R := wickAux k xs.length xs

private theorem wickAux_eq (k : α → α → R) (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    wickAux k n xs = wick k xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [wickAux, wick]
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [wick, List.length_cons, wickAux]
        apply contract_congr
        intro ys hy
        simp only [List.length_cons] at hn
        rw [ih n (by omega) ys (by omega), ih xs.length (by omega) ys (by omega)]

@[simp] theorem wick_nil (k : α → α → R) : wick k [] = 1 := rfl

theorem wick_cons (k : α → α → R) (x : α) (xs : List α) :
    wick k (x :: xs) = contract (k x) (wick k) xs := by
  change contract (k x) (wickAux k xs.length) xs = _
  exact contract_congr _ _ fun ys hy => wickAux_eq k _ ys (by omega)

@[simp] theorem contract_zero (f : α → R) (xs : List α) :
    contract f (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [contract_cons, ih]

theorem contract_scale (f : α → R) (P : List α → R) (c : R) (xs : List α) :
    contract f (fun ys => c * P ys) xs = c * contract f P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, ih (fun ys => P (x :: ys))]
    ring

theorem contract_sub (f : α → R) (P Q : List α → R) (xs : List α) :
    contract f (fun ys => P ys - Q ys) xs = contract f P xs - contract f Q xs := by
  induction xs generalizing P Q with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons, ih (fun ys => P (x :: ys)) (fun ys => Q (x :: ys))]
    ring

private theorem contract_neg (f : α → R) (P : List α → R) (xs : List α) :
    contract f (fun ys => -P ys) xs = -contract f P xs := by
  simpa using contract_scale f P (-1) xs

private theorem contract_twice (f g : α → R) (P : List α → R) (x : α) (xs : List α) :
    contract f (contract g P) (x :: xs) =
      f x * contract g P xs - g x * contract f P xs +
        contract f (contract g (fun ys => P (x :: ys))) xs := by
  simp only [contract_cons, contract_sub, contract_scale]
  ring

theorem contract_square (f : α → R) (P : List α → R) (xs : List α) :
    contract f (contract f P) xs = 0 := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih => simp only [contract_twice, ih, sub_self, add_zero]

theorem contract_anticomm (f g : α → R) (P : List α → R) (xs : List α) :
    contract f (contract g P) xs = -contract g (contract f P) xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_twice, contract_twice, ih]; ring

variable {k : α → α → R}

theorem wick_odd {xs : List α} (h : xs.length % 2 = 1) : wick k xs = 0 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [wick_cons, ← contract_zero (k x) xs]
      apply contract_congr
      intro ys hy
      simp only [List.length_cons] at h hn
      exact ih ys.length (by omega) (by omega) rfl

private theorem wick_two (x y : α) (xs : List α) :
    wick k (x :: y :: xs) =
      k x y * wick k xs - contract (k x) (contract (k y) (wick k)) xs := by
  rw [wick_cons, contract_cons, show (fun ys => wick k (y :: ys)) = _ from funext (wick_cons k y)]

private theorem contract_swap (f : α → R) (P : List α → R) (x y : α) (p s : List α)
    (h : ∀ q : List α, q.length ≤ p.length → ∀ t, P (q ++ y :: x :: t) = -P (q ++ x :: y :: t)) :
    contract f P (p ++ y :: x :: s) = -contract f P (p ++ x :: y :: s) := by
  induction p generalizing P with
  | nil =>
    have e : (fun t => P (y :: x :: t)) = (fun t => -P (x :: y :: t)) :=
      funext (h [] le_rfl)
    simp only [List.nil_append, contract_cons, e, contract_neg]
    ring
  | cons z p ih =>
    have e := ih (fun t => P (z :: t)) (fun q hq t => h (z :: q) (by simpa using hq) t)
    simp only [List.cons_append, contract_cons, h p (by simp), e]
    ring

theorem wick_swap (skew : ∀ x y, k y x = -k x y) (p s : List α) (x y : α) :
    wick k (p ++ y :: x :: s) = -wick k (p ++ x :: y :: s) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    cases p with
    | nil =>
      simp only [List.nil_append, wick_two]
      rw [skew x y, contract_anticomm]
      ring
    | cons z p =>
      simp only [List.cons_append, wick_cons]
      apply contract_swap
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

private theorem contract_repeat (f : α → R) (P : List α → R) (x : α) (p s : List α)
    (h : ∀ q : List α, q.length ≤ p.length → ∀ t, P (q ++ x :: x :: t) = 0) :
    contract f P (p ++ x :: x :: s) = 0 := by
  induction p generalizing P with
  | nil =>
    have e : (fun t => P (x :: x :: t)) = (fun _ => 0) := funext (h [] le_rfl)
    simp only [List.nil_append, contract_cons, e, contract_zero, sub_zero, sub_self]
  | cons z p ih =>
    have e := ih (fun t => P (z :: t)) (fun q hq t => h (z :: q) (by simpa using hq) t)
    simp only [List.cons_append, contract_cons, h p (by simp), e, mul_zero, sub_self]

private theorem wick_adjacent_repeat (diag : ∀ x, k x x = 0) (p s : List α) (x : α) :
    wick k (p ++ x :: x :: s) = 0 := by
  induction hn : p.length using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    cases p with
    | nil => simp only [List.nil_append, wick_two, diag, zero_mul, contract_square, sub_self]
    | cons z p =>
      simp only [List.cons_append, wick_cons]
      apply contract_repeat
      intro q hq t
      exact ih q.length (by simp only [List.length_cons] at hn; omega) q t rfl

private theorem wick_move (skew : ∀ x y, k y x = -k x y) (p q s : List α) (x : α) :
    wick k (p ++ x :: (q ++ s)) = (-1 : R) ^ q.length * wick k (p ++ (q ++ x :: s)) := by
  induction q generalizing p with
  | nil => simp
  | cons y q ih =>
    have e := ih (p ++ [y])
    simp only [List.append_assoc, List.singleton_append] at e
    rw [List.cons_append, wick_swap skew, e, List.length_cons, pow_succ, List.cons_append]
    ring

theorem wick_repeat (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (p q s : List α) (x : α) :
    wick k (p ++ x :: (q ++ x :: s)) = 0 := by
  rw [wick_move skew, ← List.append_assoc, wick_adjacent_repeat diag, mul_zero]

theorem wick_swap_blocks (skew : ∀ x y, k y x = -k x y) (p a b s : List α) :
    wick k (p ++ a ++ b ++ s) =
      (-1 : R) ^ (a.length * b.length) * wick k (p ++ b ++ a ++ s) := by
  induction a generalizing p with
  | nil => simp
  | cons x a ih =>
    have e := ih (p ++ [x])
    simp only [List.append_assoc, List.singleton_append] at e
    simp only [List.cons_append] at e
    simp only [List.append_assoc, List.cons_append, List.length_cons, Nat.add_mul, one_mul, pow_add]
    rw [e, wick_move skew, mul_assoc]

theorem wick_reverse_sign (skew : ∀ x y, k y x = -k x y) (p xs s : List α) :
    wick k (p ++ xs.reverse ++ s) = (-1 : R) ^ (xs.length / 2) * wick k (p ++ xs ++ s) := by
  match xs with
  | [] => simp
  | [_] => simp
  | x :: y :: zs =>
    have e := wick_swap_blocks skew p zs.reverse [y, x] s
    have t := wick_reverse_sign skew (p ++ [y, x]) zs s
    have signo : (-1 : R) ^ (zs.reverse.length * [y, x].length) = 1 := by
      change (-1 : R) ^ (zs.reverse.length * 2) = _
      rw [Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [signo, one_mul, t] at e
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, show (zs.length + 1 + 1) / 2 = zs.length / 2 + 1 by omega, pow_succ]
    rw [e, wick_swap skew]
    ring

private theorem contract_scale_left (f : α → R) (P : List α → R) (c : R) (xs : List α) :
    contract (fun y => c * f y) P xs = c * contract f P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, ih]; ring

theorem wick_scale_kernel (k : α → α → R) (c : R) (xs : List α) :
    wick (fun x y => c * k x y) xs = c ^ (xs.length / 2) * wick k xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    match xs with
    | [] => subst n; simp
    | [x] => simp [wick_cons]
    | x :: y :: zs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, contract_scale_left]
      have e : contract (k x) (wick (fun x y => c * k x y)) (y :: zs) =
          contract (k x) (fun us => c ^ (zs.length / 2) * wick k us) (y :: zs) := by
        apply contract_congr
        intro us hu
        simp only [List.length_cons] at hu
        exact ih zs.length (by omega) us (by omega)
      rw [e, contract_scale, show n / 2 = zs.length / 2 + 1 by omega, pow_succ', mul_assoc]

theorem wick_reverse (skew : ∀ x y, k y x = -k x y) (xs : List α) :
    wick k xs.reverse = wick (fun x y => -k x y) xs := by
  simpa using (wick_reverse_sign skew [] xs []).trans (by
    simpa using (wick_scale_kernel k (-1) xs).symm)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α R : Type*} [CommRing R]

private def partialAux (k : α → α → R) : ℕ → (List α → R) → List α → R
  | 0, P, xs => P xs
  | _ + 1, P, [] => P []
  | n + 1, P, x :: xs => partialAux k n (fun ys => P (x :: ys)) xs +
      contract (k x) (partialAux k n P) xs

def partialWick (k : α → α → R) (P : List α → R) (xs : List α) : R :=
  partialAux k xs.length P xs

private theorem partialAux_eq (k : α → α → R) (P : List α → R)
    (n : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    partialAux k n P xs = partialWick k P xs := by
  induction n using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => cases n <;> rfl
    | cons x xs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.length_cons] at hn
        simp only [partialWick, List.length_cons, partialAux]
        rw [ih n (by omega) _ xs (by omega)]
        congr 1
        apply contract_congr
        intro ys hy
        rw [ih n (by omega) P ys (by omega), ih xs.length (by omega) P ys (by omega)]

@[simp] theorem partialWick_nil (k : α → α → R) (P : List α → R) :
    partialWick k P [] = P [] := rfl

theorem partialWick_cons (k : α → α → R) (P : List α → R) (x : α) (xs : List α) :
    partialWick k P (x :: xs) = partialWick k (fun ys => P (x :: ys)) xs +
      contract (k x) (partialWick k P) xs := by
  change partialWick k _ xs + contract (k x) (partialAux k xs.length P) xs = _
  congr 1
  exact contract_congr _ _ fun ys hy => partialAux_eq k _ _ ys (by omega)

private theorem contract_add (f : α → R) (P Q : List α → R) (xs : List α) :
    contract f (fun ys => P ys + Q ys) xs = contract f P xs + contract f Q xs := by
  induction xs generalizing P Q with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons,
      ih (fun ys => P (x :: ys)) (fun ys => Q (x :: ys))]
    ring

private theorem contract_add_left (f g : α → R) (P : List α → R) (xs : List α) :
    contract (fun x => f x + g x) P xs = contract f P xs + contract g P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    rw [contract_cons, contract_cons, contract_cons, ih]
    ring

theorem partialWick_linear (k : α → α → R) (P Q : List α → R) (c : R) (xs : List α) :
    partialWick k (fun t => c * P t - Q t) xs =
      c * partialWick k P xs - partialWick k Q xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P Q with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) (fun t => Q (x :: t)) xs rfl
      have h : contract (k x) (partialWick k (fun t => c * P t - Q t)) xs =
          contract (k x) (fun t => c * partialWick k P t - partialWick k Q t) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) P Q t rfl
      simp only [partialWick_cons, e, h, contract_sub, contract_scale]
      ring

theorem partialWick_contract (k : α → α → R) (f : α → R) (P : List α → R) (xs : List α) :
    partialWick k (contract f P) xs = contract f (partialWick k P) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e := ih xs.length (by omega) (fun t => P (x :: t)) xs rfl
      have h : contract (k x) (partialWick k (contract f P)) xs =
          contract (k x) (contract f (partialWick k P)) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) P t rfl
      simp only [partialWick_cons, contract_cons, partialWick_linear, e, h, contract_add]
      rw [contract_anticomm]
      ring

theorem wick_add (k l : α → α → R) (xs : List α) :
    wick (fun x y => k x y + l x y) xs = partialWick k (wick l) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have e (f : α → R) : contract f (wick (fun x y => k x y + l x y)) xs =
          contract f (partialWick k (wick l)) xs :=
        contract_congr _ _ fun t ht => ih t.length (by omega) t rfl
      rw [wick_cons, partialWick_cons, contract_add_left, e, e,
        show (fun t => wick l (x :: t)) = _ from funext (wick_cons l x), partialWick_contract, add_comm]

theorem contract_vanish (f : α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, f x = 0) : contract f P xs = 0 := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [contract_cons, h.1, zero_mul, ih _ h.2, sub_self]

theorem contract_append (f : α → R) (P : List α → R) (xs ys : List α)
    (h : ∀ y ∈ ys, f y = 0) :
    contract f P (xs ++ ys) = contract f (fun t => P (t ++ ys)) xs := by
  induction xs generalizing P with
  | nil => exact contract_vanish f P ys h
  | cons x xs ih => rw [List.cons_append, contract_cons, contract_cons, ih]; rfl

theorem contract_sublist_congr {P Q : List α → R} (f : α → R) (xs : List α)
    (h : ∀ ys : List α, ys.Sublist xs → ys.length + 1 = xs.length → P ys = Q ys) :
    contract f P xs = contract f Q xs := by
  induction xs generalizing P Q with
  | nil => rfl
  | cons x xs ih =>
    rw [contract_cons, contract_cons, h xs (by simp) rfl]
    congr 1
    apply ih
    intro ys hy he
    exact h _ (hy.cons_cons x) (by simp [he])

theorem partialWick_append (k : α → α → R) (P : List α → R) (xs ys : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, k x y = 0) :
    partialWick k P (xs ++ ys) =
      partialWick k (fun s => partialWick k (fun t => P (s ++ t)) ys) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, partialWick_cons, partialWick_cons,
        ih xs.length (by omega) _ xs h.2 rfl, contract_append _ _ _ _ h.1]
      congr 1
      apply contract_sublist_congr
      intro t ht he
      exact ih t.length (by omega) P t (fun z hz => h.2 z (ht.subset hz)) rfl

theorem partialWick_vanish (k : α → α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = 0) : partialWick k P xs = P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [partialWick_cons, contract_vanish, add_zero, ih]
    · exact fun z hz y hy => h z (by simp [hz]) y (by simp [hy])
    · exact fun y hy => h x (by simp) y (by simp [hy])

theorem wick_add_append (k l : α → α → R) (xs ys : List α) (h : ∀ x y, y ∈ ys → k x y = 0) :
    wick (fun x y => k x y + l x y) (xs ++ ys) = partialWick k (fun s => wick l (s ++ ys)) xs := by
  rw [wick_add, partialWick_append _ _ _ _ (fun x _ => h x)]
  simp_rw [partialWick_vanish k _ ys (fun x _ => h x)]

theorem partialWick_congr (k : α → α → R) {P Q : List α → R} (xs : List α)
    (h : ∀ ys : List α, ys.Sublist xs → ys.length % 2 = xs.length % 2 → P ys = Q ys) :
    partialWick k P xs = partialWick k Q xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P Q with
  | ind n ih =>
    cases xs with
    | nil => exact h [] (by simp) rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [partialWick_cons, partialWick_cons]
      congr 1
      · apply ih xs.length (by omega) xs _ rfl
        intro ys hy he
        exact h _ (hy.cons_cons x) (by simp only [List.length_cons]; omega)
      · apply contract_sublist_congr
        intro ys hy he
        apply ih ys.length (by omega) ys _ rfl
        intro zs hz ht
        exact h zs ((hz.trans hy).cons x) (by simp only [List.length_cons]; omega)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α β ι R : Type*} [CommRing R]

private theorem contract_map (f : α → β) (q : β → R) (P : List β → R) (xs : List α) :
    contract q P (xs.map f) =
      contract (fun x => q (f x)) (fun ys => P (ys.map f)) xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, contract_cons, contract_cons, ih]
    rfl

theorem wick_map (k : β → β → R) (f : α → β) (xs : List α) :
    wick k (xs.map f) = wick (fun x y => k (f x) (f y)) xs := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons, wick_cons, wick_cons, contract_map]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by simp only [List.length_cons] at h; omega) ys rfl

private theorem contract_linear (s : Finset ι) (c : ι → R) (g : ι → α → R)
    (P : List α → R) (xs : List α) :
    contract (fun x => ∑ i ∈ s, c i * g i x) P xs =
      ∑ i ∈ s, c i * contract (g i) P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    simp only [contract_cons, ih, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]

theorem wick_linear {k : α → α → R} (skew : ∀ x y, k y x = -k x y)
    {x : α} {s : Finset ι} {c : ι → R} {g : ι → α}
    (hx : ∀ y, k x y = ∑ i ∈ s, c i * k (g i) y) (p q : List α) :
    wick k (p ++ x :: q) = ∑ i ∈ s, c i * wick k (p ++ g i :: q) := by
  have front (y : α) : wick k (p ++ y :: q) =
      (-1 : R) ^ p.length * wick k (y :: (p ++ q)) := by
    simpa using wick_swap_blocks skew [] p [y] q
  simp only [front, wick_cons]
  rw [funext hx, contract_linear, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {A R S : Type*} [CommRing R] [CommRing S] {r : ℕ}

abbrev weight (xs : List (A × Mode r)) := energy (xs.map Prod.snd)

theorem weight_cons (x : A × Mode r) (xs : List (A × Mode r)) :
    weight (x :: xs) = 2 * x.2.2 + 1 + weight xs := rfl

private theorem wick_graded (D : ℕ → R → S → Prop)
    (h₀ : ∀ n, D n 0 0) (h₁ : D 0 1 1)
    (hsub : ∀ {n x y z w}, D n x y → D n z w → D n (x - z) (y - w))
    (hmul : ∀ {n m x y z w}, D n x y → D m z w → D (n + m) (x * z) (y * w))
    (k : A × Mode r → A × Mode r → R) (l : A × Mode r → A × Mode r → S)
    (h : ∀ x y, D (x.2.2 + y.2.2 + 1) (k x y) (l x y)) (xs : List (A × Mode r)) :
    D (weight xs / 2) (wick k xs) (wick l xs) := by
  have recu (x : A × Mode r) (ys : List (A × Mode r)) (d : ℕ)
      (P : List (A × Mode r) → R) (Q : List (A × Mode r) → S)
      (hp : ∀ zs : List (A × Mode r), zs.length + 1 = ys.length →
        D ((d + weight zs) / 2) (P zs) (Q zs)) :
      D ((d + weight (x :: ys)) / 2) (contract (k x) P ys) (contract (l x) Q ys) := by
    induction ys generalizing d P Q with
    | nil => exact h₀ _
    | cons y ys ih =>
      rw [contract_cons, contract_cons]
      apply hsub
      · rw [show (d + weight (x :: y :: ys)) / 2 =
          x.2.2 + y.2.2 + 1 + (d + weight ys) / 2 by rw [weight_cons, weight_cons]; omega]
        exact hmul (h x y) (hp ys rfl)
      · rw [show d + weight (x :: y :: ys) = d + (2 * y.2.2 + 1) + weight (x :: ys) by
          simp only [weight_cons]; omega]
        refine ih _ _ _ fun zs hz => ?_
        simpa only [weight_cons, add_assoc] using hp (y :: zs) (by simp [hz])
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simpa [weight, energy] using h₁
    | cons x xs =>
      rw [wick_cons, wick_cons, ← zero_add (weight (x :: xs))]
      refine recu _ _ _ _ _ fun ys hy => ?_
      rw [zero_add]
      exact ih ys.length (by simp only [List.length_cons] at hn; omega) ys rfl

theorem wick_scale_energy (k : A × Mode r → A × Mode r → R) (c : R) (xs : List (A × Mode r)) :
    wick (fun x y => c ^ (x.2.2 + y.2.2 + 1) * k x y) xs =
      c ^ (weight xs / 2) * wick k xs := by
  refine wick_graded (fun n a b => a = c ^ n * b) (by simp) (by simp) ?_ ?_ _ k
    (fun _ _ => rfl) xs
  · rintro n _ _ _ _ rfl rfl
    rw [mul_sub]
  · rintro n m _ _ _ _ rfl rfl
    rw [pow_add, mul_mul_mul_comm]

open Polynomial

def BinaryForm (n : ℕ) (p q : R[X]) : Prop := p.natDegree ≤ n ∧ p.reflect n = q

theorem BinaryForm.zero (n : ℕ) : BinaryForm n (0 : R[X]) 0 := by
  simp [BinaryForm]

theorem BinaryForm.const (a : R) : BinaryForm 0 (C a) (C a) := by
  simp [BinaryForm, reflect_C]

theorem BinaryForm.mul {n m : ℕ} {a b p q : R[X]} (h : BinaryForm n a b)
    (h' : BinaryForm m p q) : BinaryForm (n + m) (a * p) (b * q) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1),
    by rw [reflect_mul a p h.1 h'.1, h.2, h'.2]⟩

theorem BinaryForm.pow {n : ℕ} {a b : R[X]} (h : BinaryForm n a b) (k : ℕ) :
    BinaryForm (n * k) (a ^ k) (b ^ k) := by
  induction k with
  | zero => simpa using BinaryForm.const (1 : R)
  | succ k ih => simpa [mul_add, pow_succ] using ih.mul h

theorem wick_form (k l : A × Mode r → A × Mode r → R[X]) (m : ℕ)
    (h : ∀ x y, BinaryForm (m * (x.2.2 + y.2.2 + 1)) (k x y) (l x y)) (xs : List (A × Mode r)) :
    BinaryForm (m * (weight xs / 2)) (wick k xs) (wick l xs) := by
  refine wick_graded (fun n => BinaryForm (m * n)) (fun _ => BinaryForm.zero _)
    (by simpa using BinaryForm.const (1 : R)) ?_ ?_ k l h xs
  · intro n x y z w h₁ h₂
    exact ⟨(natDegree_sub_le x z).trans (max_le h₁.1 h₂.1),
      by rw [reflect_sub, h₁.2, h₂.2]⟩
  · intro n p x y z w h₁ h₂
    rw [mul_add]
    exact h₁.mul h₂

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

def Wedge (r : ℕ) := {x : List (Mode r) // x.Pairwise (fun a b => toLex a < toLex b)}

variable {R : Type*} [CommRing R] {r : ℕ}

theorem energy_mod_two (x : List (Mode r)) : energy x % 2 = x.length % 2 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change (2 * a.2 + 1 + energy x) % 2 = (x.length + 1) % 2
    omega

theorem Wedge.nodup (w : Wedge r) : w.val.Nodup :=
  w.property.imp (fun h h' => (ne_of_lt h) (congrArg toLex h'))

def Alternates (φ : List (Mode r) → R) : Prop :=
  (∀ p x y s, φ (p ++ x :: y :: s) = -φ (p ++ y :: x :: s)) ∧
  (∀ p q s x, φ (p ++ x :: (q ++ x :: s)) = 0)

private theorem Alternates.repeat {φ : List (Mode r) → R} (h : Alternates φ)
    (x : List (Mode r)) (hx : ¬x.Nodup) (p : List (Mode r)) : φ (p ++ x) = 0 := by
  induction x generalizing p with
  | nil => exact (hx List.nodup_nil).elim
  | cons a x ih =>
    by_cases ha : a ∈ x
    · obtain ⟨q, s, rfl⟩ := List.append_of_mem ha
      exact h.2 p q s a
    · simpa using ih (fun ht => hx (ht.cons ha)) (p ++ [a])

private theorem perm_sign {x y : List (Mode r)} (h : x.Perm y) :
    ∃ c : R, ∀ φ : List (Mode r) → R, Alternates φ → ∀ p, φ (p ++ x) = c * φ (p ++ y) := by
  induction h with
  | nil => exact ⟨1, fun _ _ _ => (one_mul _).symm⟩
  | cons a _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun φ hφ p => by simpa using hc φ hφ (p ++ [a])⟩
  | swap a b s =>
    exact ⟨-1, fun φ hφ p => by rw [neg_one_mul, hφ.1 p b a s]⟩
  | trans _ _ ih ij =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := ij
    exact ⟨c * d, fun φ hφ p => by rw [hc φ hφ, hd φ hφ, mul_assoc]⟩

theorem normalize (R : Type*) [CommRing R] {r : ℕ} (x : List (Mode r)) :
    ∃ A : Wedge r →₀ R, (∀ y ∈ A.support, x.Perm y.val) ∧
      ∀ φ : List (Mode r) → R, Alternates φ →
        φ x = Finsupp.linearCombination R (fun y : Wedge r => φ y.val) A := by
  classical
  by_cases hx : x.Nodup
  · let rel (a b : Mode r) := toLex a ≤ toLex b
    have : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
    have : IsTrans _ rel := ⟨fun _ _ _ => le_trans⟩
    have hp := (List.perm_insertionSort rel x).symm
    let w : Wedge r := ⟨_, ((List.pairwise_insertionSort rel x).and (hp.nodup_iff.mp hx)).imp
      (fun h => lt_of_le_of_ne h.1 (toLex.injective.ne h.2))⟩
    obtain ⟨c, hc⟩ := perm_sign (R := R) hp
    refine ⟨Finsupp.single w c, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]
      exact hp
    · intro φ hφ
      rw [Finsupp.linearCombination_single, smul_eq_mul]
      exact hc φ hφ []
  · refine ⟨0, by simp, ?_⟩
    intro φ hφ
    rw [map_zero]
    exact hφ.repeat x hx []

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {R α ι : Type*} [CommRing R] {r : ℕ}

private theorem contract_mem (M : Submodule R (ι → R)) (f : α → R) (P : ι → List α → R)
    (xs : List α) (h : ∀ ys : List α, ys.Sublist xs → ys.length + 1 = xs.length →
      (fun i => P i ys) ∈ M) :
    (fun i => contract f (P i) xs) ∈ M := by
  induction xs generalizing P with
  | nil => exact M.zero_mem
  | cons x xs ih =>
    have hc := ih (fun i s => P i (x :: s))
      (fun ys hy he => h (x :: ys) (hy.cons_cons x) (by simp [he]))
    exact M.sub_mem (M.smul_mem (f x) (h xs (by simp) rfl)) hc

theorem partial_mem (M : Submodule R (ι → R)) (k : α → α → R) (P : ι → List α → R)
    (xs : List α) (h : ∀ ys : List α, ys.Sublist xs → (fun i => P i ys) ∈ M) :
    (fun i => partialWick k (P i) xs) ∈ M := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs P with
  | ind n ih =>
    cases xs with
    | nil => exact h [] (by simp)
    | cons x xs =>
      simp only [List.length_cons] at hn
      have hu := ih xs.length (by omega) (fun i s => P i (x :: s)) xs
        (fun ys hy => h (x :: ys) (hy.cons_cons x)) rfl
      have hc := contract_mem M (k x) (fun i => partialWick k (P i)) xs
        (fun ys hy he => ih ys.length (by omega) P ys
          (fun zs hz => h zs ((hz.trans hy).cons x)) rfl)
      simp only [partialWick_cons]
      exact M.add_mem hu hc

variable {l : α → α → R}

theorem alternates_map (skew : ∀ x y, l y x = -l x y) (diag : ∀ x, l x x = 0)
    (c : Mode r → α) (ys : List α) :
    Alternates (fun xs => wick l (xs.map c ++ ys)) := by
  constructor
  · intro p x y s
    simpa using wick_swap skew (p.map c) (s.map c ++ ys) (c y) (c x)
  · intro p q s x
    simpa using wick_repeat skew diag (p.map c) (q.map c) (s.map c ++ ys) (c x)

theorem wick_factor (k : α → α → R) (skew : ∀ x y, l y x = -l x y)
    (diag : ∀ x, l x x = 0) (c : Mode r → α) (xs : List α)
    (rows : ∀ x ∈ xs, ∃ (s : Finset ℕ) (q : ℕ → R) (g : ℕ → Mode r),
      ∀ y, l x y = ∑ i ∈ s, q i * l (c (g i)) y) :
    ∃ v : Wedge r →₀ R, ∀ ys : List α, (∀ x y, y ∈ ys → k x y = 0) →
      wick (fun x y => k x y + l x y) (xs ++ ys) =
        ∑ z ∈ v.support, v z * wick l (z.val.map c ++ ys) := by
  classical
  let W (u : Wedge r) (ys : List α) := wick l (u.val.map c ++ ys)
  let M := (Finsupp.linearCombination R W).range
  have residual (s : List α) (hs : s ⊆ xs) (p : List (Mode r)) :
      (fun ys => wick l (p.map c ++ s ++ ys)) ∈ M := by
    induction s generalizing p with
    | nil =>
      obtain ⟨v, _, hv⟩ := normalize R p
      refine ⟨v, funext fun ys => ?_⟩
      simpa [W, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
        using (hv _ (alternates_map skew diag c ys)).symm
    | cons x s ih =>
      obtain ⟨t, q, g, he⟩ := rows x (hs (by simp))
      have hs' : s ⊆ xs := fun y hy => hs (by simp [hy])
      have hv := M.sum_mem (fun i (_ : i ∈ t) => M.smul_mem (q i) (ih hs' (p ++ [g i])))
      convert hv using 1
      funext ys
      simpa [Finset.sum_apply] using wick_linear skew he (p.map c) (s ++ ys)
  obtain ⟨v, hv⟩ := partial_mem M k (fun ys s => wick l (s ++ ys)) xs
    (fun s hs => residual s hs.subset [])
  refine ⟨v, fun ys h => ?_⟩
  rw [wick_add_append k l xs ys h]
  simpa [W, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using
    (congrFun hv ys).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {R α β : Type*} [CommRing R] {r : ℕ} {k : α → α → R}

theorem wick_alternates (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (label : Mode r → α) (a b : List α) :
    Alternates (fun xs => wick k (a ++ xs.map label ++ b)) := by
  constructor
  · intro p x y s
    simpa using wick_swap skew (a ++ p.map label) (s.map label ++ b) (label y) (label x)
  · intro p q s x
    simpa using wick_repeat skew diag (a ++ p.map label) (q.map label) (s.map label ++ b) (label x)

theorem substitute_modes (skew : ∀ x y, k y x = -k x y) (diag : ∀ x, k x x = 0)
    (source : β → α) (target : Mode r → α) (bound : β → ℕ)
    (rows : ∀ x, ∃ (s : Finset ℕ) (q : ℕ → R) (g : ℕ → Mode r),
      (∀ i ∈ s, 2 * (g i).2 + 1 ≤ bound x) ∧
      ∀ y, k (source x) y = ∑ i ∈ s, q i * k (target (g i)) y)
    (xs : List β) (p : List (Mode r)) :
    ∃ v : Wedge r →₀ R,
      (∀ y ∈ v.support, energy y.val ≤ energy p + (xs.map bound).sum ∧
        y.val.length = p.length + xs.length) ∧
      ∀ a b : List α, wick k (a ++ p.map target ++ xs.map source ++ b) =
        Finsupp.linearCombination R (fun y : Wedge r => wick k (a ++ y.val.map target ++ b)) v := by
  classical
  induction xs generalizing p with
  | nil =>
    obtain ⟨v, hv, he⟩ := normalize R p
    refine ⟨v, ?_, fun a b => ?_⟩
    · intro y hy
      have h := (hv y hy).symm
      exact ⟨(h.map (fun i => 2 * i.2 + 1)).sum_eq.le, h.length_eq⟩
    · simpa using he _ (wick_alternates skew diag target a b)
  | cons x xs ih =>
    obtain ⟨s, q, g, hb, hrow⟩ := rows x
    choose v hv he using fun i => ih (p ++ [g i])
    refine ⟨∑ i ∈ s, q i • v i, ?_, ?_⟩
    · intro y hy
      rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hy
      obtain ⟨i, hi, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hiy : y ∈ (v i).support := by
        rw [Finsupp.mem_support_iff]
        intro hy'
        simp [hy'] at hy
      obtain ⟨h₁, h₂⟩ := hv i y hiy
      have := hb i hi
      simp only [energy, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil] at h₁ h₂ ⊢
      omega
    · intro a b
      have hl := wick_linear skew hrow (a ++ p.map target) (xs.map source ++ b)
      simp only [map_sum, map_smul, smul_eq_mul, ← he]
      simpa using hl

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

private theorem place_single (U : Tensor F A) (s : A ⊕ Unit) :
    place (fun _ => s) U ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_bound U
  have bound := place_mono (fun _ : A => s) (hn.trans (natCast_le (Nat.le_succ n)))
  have hs : Finset.univ.image (fun _ : A => s) = {s, s} := by
    ext t
    simp [eq_comm]
  rw [← shared_all F (n + 1), place_shared, hs, ← wire, wire_self F s (Nat.succ_pos n)] at bound
  exact bound

variable {g : Tensor F (A ⊕ Unit) →+* ℝ}

theorem preparation (hg : Monotone g) (U : Raw F A) :
    Real.log (g (pad Unit (ofRaw U))) ≤
      ∑ i, dist g (.inl i) (.inr ()) * Real.log (Fintype.card (U.leg i)) := by
  by_cases h : ofRaw U = 0
  · rw [h, (padding Unit).zero, map_zero, Real.log_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (dist_nonneg g hg _ _) (by positivity)
  let p : A → A ⊕ Unit := fun _ => .inr ()
  have h0 := hg (place_single (ofRaw U) (.inr ()))
  have hcost : Real.log (g (place p (ofRaw U))) ≤ 0 :=
    Real.log_nonpos (price_place_pos g hg p h).le (by simpa using h0)
  have hs := (abs_sub_le_iff.mp (price_transport g hg U h Sum.inl p)).1
  rw [place_inl] at hs
  exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hcost)).trans hs

theorem preparation_lower (hg : Monotone g) {f : Tensor F A →+* ℝ}
    (he : ∀ T, g (pad Unit T) = f T) :
    1 ≤ ∑ i, dist g (.inl i) (.inr ()) := by
  have h := preparation hg (Raw.diag F A (Fin 2))
  rw [he, diag_fin, map_natCast] at h
  change Real.log (2 : ℕ) ≤ ∑ i, dist g (.inl i) (.inr ()) * Real.log (Fintype.card (Fin 2)) at h
  rw [Fintype.card_fin, ← Finset.sum_mul] at h
  exact (le_mul_iff_one_le_left (Real.log_pos (by norm_num))).mp h

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable {α R S : Type*} [CommRing R] [CommRing S]

private theorem contract_scale_rows (c : R) (f g : α → R) (P : List α → R) (xs : List α) :
    contract (fun x => c * f x * g x) (fun t => (t.map f).prod * P t) xs =
      c * (xs.map f).prod * contract g P xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih =>
    simp only [contract_cons, List.map_cons, List.prod_cons]
    simp only [mul_assoc (f x)]
    rw [contract_scale, ih (fun t => P (x :: t))]
    ring

theorem wick_scale_rows (k : α → α → R) (f : α → R) (xs : List α) :
    wick (fun x y => f x * f y * k x y) xs = (xs.map f).prod * wick k xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, List.map_cons, List.prod_cons, ← contract_scale_rows]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by omega) ys rfl

private theorem contract_eq_on (f g : α → R) (P : List α → R) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : contract f P xs = contract g P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [contract_cons, contract_cons, h.1, ih _ h.2]

theorem wick_eq_on (k l : α → α → R) (xs : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k x y = l x y) : wick k xs = wick l xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hn
      have head (z : α) (hz : z ∈ xs) : k x z = l x z := h x (by simp) z (by simp [hz])
      rw [wick_cons, wick_cons, contract_eq_on _ _ _ _ head]
      apply contract_sublist_congr
      intro ys hy he
      apply ih ys.length (by omega) ys _ rfl
      intro y h₁ z h₂
      exact h y (List.mem_cons_of_mem _ (hy.subset h₁)) z (List.mem_cons_of_mem _ (hy.subset h₂))

private theorem contract_hom (f : R →+* S) (g : α → R) (P : List α → R) (xs : List α) :
    f (contract g P xs) = contract (fun x => f (g x)) (fun t => f (P t)) xs := by
  induction xs generalizing P with
  | nil => simp
  | cons x xs ih => rw [contract_cons, contract_cons, map_sub, map_mul, ih]

theorem wick_hom (f : R →+* S) (k : α → α → R) (xs : List α) :
    f (wick k xs) = wick (fun x y => f (k x y)) xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at hn
      rw [wick_cons, wick_cons, contract_hom]
      apply contract_congr
      intro ys hy
      exact ih ys.length (by omega) ys rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset Real

abbrev LevelLE (r e : ℕ) := {w : Wedge r // energy w.val ≤ e}

variable {r e : ℕ}

private def modes (r e : ℕ) : Finset (Mode r) := univ ×ˢ range e

private def used (w : LevelLE r e) := w.val.val.toFinset

private theorem used_mem (w : LevelLE r e) : used w ∈ (modes r e).powerset := by
  rw [mem_powerset]
  intro i hi
  have h : 2 * i.2 + 1 ≤ energy w.val.val :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_toFinset.mp hi))
  have := w.property
  simp only [modes, mem_product, mem_univ, true_and, mem_range]
  omega

theorem Wedge.toFinset_injective : Function.Injective (fun w : Wedge r => w.val.toFinset) := by
  intro x y h
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (asymm h₁ h₂).elim) x.property y.property
  apply (List.perm_ext_iff_of_nodup x.nodup y.nodup).mpr
  intro i
  exact List.mem_toFinset.symm.trans ((congrArg (i ∈ ·) h).to_iff.trans List.mem_toFinset)

private theorem used_inj : Function.Injective (used (r := r) (e := e)) :=
  fun _ _ h => Subtype.ext (Wedge.toFinset_injective h)

noncomputable instance (r e : ℕ) : Fintype (LevelLE r e) :=
  Fintype.ofInjective (fun w => (⟨used w, used_mem w⟩ : ↥(modes r e).powerset))
    (fun _ _ h => used_inj (congrArg Subtype.val h))

private noncomputable def weightFromDimension (t : ℝ) (j : ℕ) := exp (-t * (2 * j + 1))

private theorem weight_prod (t : ℝ) (w : LevelLE r e) :
    ∏ i ∈ used w, weightFromDimension t i.2 = exp (-t * energy w.val.val) := by
  unfold weightFromDimension
  rw [← exp_sum, ← mul_sum]
  have he := List.sum_toFinset (fun i : Mode r => 2 * i.2 + 1) w.val.nodup
  change ∑ i ∈ used w, (2 * i.2 + 1) = energy w.val.val at he
  rw [← he]
  push_cast
  rfl

private theorem partition_bound (r e : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Fintype.card (LevelLE r e) * exp (-t * e) ≤
      ∏ i ∈ modes r e, (1 + weightFromDimension t i.2) := by
  classical
  let g (a : Finset (Mode r)) := ∏ i ∈ a, weightFromDimension t i.2
  calc
    _ = ∑ _w : LevelLE r e, exp (-t * e) := by simp
    _ ≤ ∑ w : LevelLE r e, g (used w) := by
      apply sum_le_sum
      intro w _
      rw [show g (used w) = _ from weight_prod t w]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr w.property) (neg_nonpos.mpr ht))
    _ = ∑ a ∈ (univ : Finset (LevelLE r e)).image used, g a :=
      (sum_image used_inj.injOn).symm
    _ ≤ ∑ a ∈ (modes r e).powerset, g a := by
      apply sum_le_sum_of_subset_of_nonneg
      · rintro _ ha
        obtain ⟨w, _, rfl⟩ := mem_image.mp ha
        exact used_mem w
      · intro a _ _
        exact prod_nonneg (fun _ _ => exp_nonneg _)
    _ = _ := (prod_one_add _).symm

private theorem sum_weight (e : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ range e, weightFromDimension t j ≤ 1 / t := by
  apply (le_div_iff₀ ht).mpr
  rw [sum_mul]
  let f (j : ℕ) := exp (-t * j)
  calc
    _ ≤ ∑ j ∈ range e, (f j - f (j + 1)) := by
      apply sum_le_sum
      intro j _
      have h₁ : weightFromDimension t j ≤ f (j + 1) := by
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
        push_cast
        linarith
      have h₂ : f (j + 1) * exp t = f j := by
        unfold f
        rw [← exp_add]
        congr 1
        push_cast
        ring
      calc
        _ ≤ f (j + 1) * t := mul_le_mul_of_nonneg_right h₁ ht.le
        _ ≤ f (j + 1) * (exp t - 1) :=
          mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (add_one_le_exp t)) (exp_nonneg _)
        _ = _ := by rw [mul_sub, h₂, mul_one]
    _ = f 0 - f e := sum_range_sub' _ _
    _ ≤ 1 := by simp [f, exp_nonneg]

private theorem card_bound (r e : ℕ) {t : ℝ} (ht : 0 < t) :
    Fintype.card (LevelLE r e) ≤ exp (r / t + t * e) := by
  rw [exp_add, ← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg, ← neg_mul]
  calc
    _ ≤ ∏ i ∈ modes r e, (1 + weightFromDimension t i.2) := partition_bound r e ht.le
    _ ≤ exp (∑ i ∈ modes r e, weightFromDimension t i.2) := by
      rw [exp_sum]
      apply prod_le_prod₀
      · intro i _; unfold weightFromDimension; positivity
      · intro i _; rw [add_comm]; exact add_one_le_exp _
    _ ≤ _ := by
      apply exp_le_exp.mpr
      rw [modes, sum_product]
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left (sum_weight e ht) (Nat.cast_nonneg (α := ℝ) r)

theorem card_levelLE (r e : ℕ) :
    Fintype.card (LevelLE r e) ≤ exp (2 * sqrt ((r : ℝ) * e)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa [modes] using partition_bound 0 e (le_refl 0)
  rcases eq_or_ne e 0 with rfl | he
  · simpa [modes] using partition_bound r 0 (le_refl 0)
  let z := sqrt ((r : ℝ) * e)
  have hz : 0 < z := by unfold z; positivity
  have he' : (0 : ℝ) < e := by positivity
  have hsq : z ^ 2 = (r : ℝ) * e := sq_sqrt (by positivity)
  have h : (r : ℝ) / (z / e) = z := by
    rw [div_div_eq_mul_div, ← hsq, pow_two, mul_div_cancel_right₀ _ hz.ne']
  simpa only [h, div_mul_cancel₀ _ he'.ne', ← two_mul] using
    card_bound r e (div_pos hz he')

abbrev Level (r e : ℕ) := {w : Wedge r // energy w.val = e}

def Level.include (r e : ℕ) : Level r e ↪ LevelLE r e :=
  ⟨fun w => ⟨w.val, w.property.le⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : LevelLE r e => x.val) h)⟩

noncomputable instance (r e : ℕ) : Fintype (Level r e) :=
  Fintype.ofInjective (Level.include r e) (Level.include r e).injective

theorem card_level (r e : ℕ) :
    Fintype.card (Level r e) ≤ exp (2 * sqrt ((r : ℝ) * e)) :=
  (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (Level.include r e).injective)).trans
    (card_levelLE r e)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Finset

private def ordered (s : Finset ℕ) : Wedge 1 :=
  ⟨(s.sort (· ≤ ·)).map (fun k => (0, k)), by
    rw [List.pairwise_map]
    simpa only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or] using
      s.sortedLT_sort.pairwise⟩

private theorem ordered_injective : Function.Injective ordered := by
  intro x y h
  simpa [ordered, Function.comp_def] using
    congrArg (fun w : Wedge 1 => (w.val.map Prod.snd).toFinset) h

private theorem energy_ordered (s : Finset ℕ) : energy (ordered s).val = ∑ i ∈ s, (2 * i + 1) := by
  simp only [energy, ordered, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (s.sort_nodup _), sort_toFinset]

variable {m e : ℕ}

private abbrev Index (m : ℕ) := Sigma (fun _ : Fin m => Mode 1)

private def code (π : Equiv.Perm (Fin m)) (i : Index m) := m * i.2.2 + (π i.1).val

private theorem code_injective (π : Equiv.Perm (Fin m)) : Function.Injective (code π) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  change m * k.2 + (π i).val = m * l.2 + (π j).val at h
  have hi := (π i).isLt
  have hj := (π j).isLt
  have hij : i = j := π.injective (Fin.ext (by
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
      congrArg (· % m) h))
  have hkl : k = l := Prod.ext (Subsingleton.elim _ _) (by
    simpa only [Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, add_zero] using congrArg (· / m) h)
  rw [hij, hkl]

private def positions (x : Fin m → Level 1 e) : Finset (Index m) :=
  univ.sigma fun i => (x i).val.val.toFinset

private def pack (π : Equiv.Perm (Fin m)) (x : Fin m → Level 1 e) : Wedge 1 :=
  ordered ((positions x).image (code π))

private theorem pack_injective (π : Equiv.Perm (Fin m)) : Function.Injective (pack (e := e) π) := by
  intro x y h
  have hp := image_injective (code_injective π) (ordered_injective h)
  funext i
  apply Subtype.ext
  apply Wedge.toFinset_injective
  ext k
  simpa only [positions, mem_sigma, mem_univ, true_and] using
    (congrArg (fun s : Finset (Index m) => ⟨i, k⟩ ∈ s) hp).to_iff

private theorem energy_pack (x : Fin m → Level 1 e) :
    energy (pack (.refl _) x).val + energy (pack Fin.revPerm x).val = 2 * (m ^ 2 * e) := by
  simp only [pack, energy_ordered, sum_image (code_injective _).injOn, ← sum_add_distrib]
  have he (j : Index m) : 2 * code (.refl _) j + 1 + (2 * code Fin.revPerm j + 1) =
      2 * m * (2 * j.2.2 + 1) := by
    have h : j.1.val + (Fin.revPerm j.1).val + 1 = m := by
      change j.1.val + (m - (j.1.val + 1)) + 1 = m
      have := j.1.isLt
      omega
    unfold code
    simp only [Equiv.refl_apply]
    nlinarith only [h]
  simp_rw [he]
  rw [← mul_sum, positions, sum_sigma]
  have h (i : Fin m) : ∑ k ∈ (x i).val.val.toFinset, (2 * k.2 + 1) = e := by
    rw [List.sum_toFinset _ (x i).val.nodup]
    exact (x i).property
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

private def store (x : Fin m → Level 1 e) : Bool × LevelLE 1 (m ^ 2 * e) :=
  if h : energy (pack (.refl _) x).val ≤ m ^ 2 * e then (false, ⟨pack (.refl _) x, h⟩)
  else (true, ⟨pack Fin.revPerm x, by have := energy_pack x; omega⟩)

private theorem store_injective : Function.Injective (store (m := m) (e := e)) := by
  intro x y h
  unfold store at h
  split_ifs at h
  · exact pack_injective _ (congrArg (fun s => s.2.val) h)
  · cases congrArg Prod.fst h
  · cases congrArg Prod.fst h
  · exact pack_injective _ (congrArg (fun s => s.2.val) h)

theorem largest_level (b : ℕ) :
    ∃ g ≤ b, Fintype.card (LevelLE 1 b) ≤ (b + 1) * Fintype.card (Level 1 g) := by
  let f : LevelLE 1 b → (Σ i : Fin (b + 1), Level 1 i) :=
    fun x => ⟨⟨energy x.val.val, Nat.lt_succ_of_le x.property⟩, ⟨x.val, rfl⟩⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun x : (Σ i : Fin (b + 1), Level 1 i) => x.2.val) h)
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i : Fin (b + 1) => Fintype.card (Level 1 i))
    univ_nonempty
  refine ⟨j.val, by have := j.isLt; omega, (Fintype.card_le_of_injective f hf).trans ?_⟩
  rw [Fintype.card_sigma]
  simpa using sum_le_card_nsmul univ _ _ hj

theorem interleave_level (m e : ℕ) :
    ∃ g ≤ m ^ 2 * e, Fintype.card (Level 1 e) ^ m ≤ 2 * (m ^ 2 * e + 1) * Fintype.card (Level 1 g) := by
  obtain ⟨g, hg, hb⟩ := largest_level (m ^ 2 * e)
  refine ⟨g, hg, ?_⟩
  have hs := Fintype.card_le_of_injective _ (store_injective (m := m) (e := e))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hs
  rw [mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left 2 hb)

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

private theorem lex_one (a b : Mode 1) : toLex a < toLex b ↔ a.2 < b.2 := by
  rw [Prod.Lex.toLex_lt_toLex, Subsingleton.elim a.1 b.1]
  simp

private theorem length_bound (xs : List (Mode 1)) (n : ℕ)
    (h : xs.Pairwise fun a b => toLex a < toLex b) (hn : ∀ a ∈ xs, n ≤ a.2) :
    xs.length ^ 2 + 2 * n * xs.length ≤ energy xs := by
  induction xs generalizing n with
  | nil => simp [energy]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    have h₀ := hn a (by simp)
    have h₁ := ih (n + 1) hl (fun b hb => Nat.succ_le_of_lt
      (lt_of_le_of_lt h₀ ((lex_one a b).mp (ha b hb))))
    change (l.length + 1) ^ 2 + 2 * n * (l.length + 1) ≤ 2 * a.2 + 1 + energy l
    nlinarith only [h₀, h₁]

theorem Wedge.length_sq_le (w : Wedge 1) : w.val.length ^ 2 ≤ energy w.val := by
  simpa using length_bound w.val 0 w.property (by simp)

private def encode : ℕ → List Bool → List (Mode 1)
  | _, [] => []
  | j, b :: l =>
    (0, 4 * j + b.toNat) :: (0, 4 * j + 2 + (!b).toNat) :: encode (j + 1) l

private theorem encode_order (j : ℕ) (l : List Bool) :
    (∀ a ∈ encode j l, 4 * j ≤ a.2) ∧ (encode j l).Pairwise (fun a b => toLex a < toLex b) := by
  induction l generalizing j with
  | nil => simp [encode]
  | cons b l ih =>
    obtain ⟨hl, hp⟩ := ih (j + 1)
    have h₁ : b.toNat ≤ 1 := by cases b <;> decide
    have h₂ : (!b).toNat ≤ 1 := by cases b <;> decide
    simp only [encode, List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨by omega, by omega, fun a ha => ?_⟩,
      ⟨by rw [lex_one]; omega, fun a ha => ?_⟩, fun a ha => ?_, hp⟩
    all_goals have := hl a ha
    · omega
    · rw [lex_one]; omega
    · rw [lex_one]; omega

private theorem encode_energy (j : ℕ) (l : List Bool) :
    energy (encode j l) = 8 * l.length ^ 2 + 16 * j * l.length := by
  induction l generalizing j with
  | nil => simp [encode, energy]
  | cons b l ih =>
    change 2 * (4 * j + b.toNat) + 1 + (2 * (4 * j + 2 + (!b).toNat) + 1 + energy (encode (j + 1) l)) = _
    rw [ih, List.length_cons]
    cases b <;> simp <;> ring

private theorem encode_injective (j : ℕ) : Function.Injective (encode j) := by
  intro l l' he
  induction l generalizing j l' with
  | nil => cases l' <;> simp_all [encode]
  | cons b l ih =>
    cases l' with
    | nil => simp [encode] at he
    | cons c l' =>
      simp only [encode, List.cons.injEq, Prod.mk.injEq, true_and] at he
      have : b = c := by cases b <;> cases c <;> simp_all
      rw [this, ih _ he.2.2]

def bitCode (n : ℕ) : (Fin n → Bool) ↪ {w : Wedge 1 // energy w.val = 8 * n ^ 2} where
  toFun x := ⟨⟨encode 0 (List.ofFn x), (encode_order _ _).2⟩, by simp [encode_energy]⟩
  inj' _ _ h := List.ofFn_inj.mp (encode_injective 0 (congrArg (fun x => x.val.val) h))

private theorem encode_length (k : ℕ) (xs : List Bool) : (encode k xs).length = 2 * xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [encode, List.length_cons, ih]; omega

theorem bitCode_length {n : ℕ} (x : Fin n → Bool) : (bitCode n x).val.val.length = 2 * n := by
  change (encode 0 (List.ofFn x)).length = _
  rw [encode_length, List.length_ofFn]

private theorem encode_support (k : ℕ) (xs : List Bool) (j : Mode 1) (h : j ∈ encode k xs) :
    j.2 < 4 * (k + xs.length) := by
  induction xs generalizing k with
  | nil => simp [encode] at h
  | cons x xs ih =>
    simp only [encode, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · cases x <;> simp; omega
    · cases x <;> simp <;> omega
    · have := ih _ h
      simp only [List.length_cons]
      omega

theorem bitCode_support {n : ℕ} (x : Fin n → Bool) (j : Mode 1) (h : j ∈ (bitCode n x).val.val) :
    j.2 < 4 * n := by
  simpa using encode_support 0 (List.ofFn x) j h

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Width

abbrev Slot := Bool × Mode 1

def slots (a b : Wedge 1) : List Slot :=
  a.val.map (false, ·) ++ b.val.reverse.map (true, ·)

private theorem eq_wedge {a b : Wedge 1} (h : ∀ i, i ∈ a.val ↔ i ∈ b.val) : a = b := by
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (asymm h₁ h₂).elim) a.property b.property
  exact (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr h

theorem slots_inj {a b a' b' : Wedge 1} (h : (slots a b).Perm (slots a' b')) :
    a = a' ∧ b = b' := by
  constructor
  · apply eq_wedge
    intro i
    simpa [slots] using h.mem_iff (a := (false, i))
  · apply eq_wedge
    intro i
    simpa [slots] using h.mem_iff (a := (true, i))

theorem slots_nodup (a b : Wedge 1) : (slots a b).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨a.nodup.map (fun _ _ h => congrArg Prod.snd h),
    (List.nodup_reverse.mpr b.nodup).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  simp

variable (w : Bool → ℝ)

def weight (x : Slot) : ℝ := (2 * (x.2.2 : ℝ) + 1) / w x.1

def other (x : Slot) := ⌊(weight w x * w (!x.1) + 1) / 2⌋₊

def start (x : Slot) := if x.1 then x.2.2 else other w x

def order (x : Slot) := if x.1 then other w x else x.2.2

def cost (x : Slot) := 2 * (start w x + order w x) + 1

theorem weight_pos {x : Slot} (h : 0 < w x.1) : 0 < weight w x :=
  div_pos (by positivity) h

private theorem weight_mul {x : Slot} (h : 0 < w x.1) :
    weight w x * w x.1 = 2 * (x.2.2 : ℝ) + 1 := div_mul_cancel₀ _ h.ne'

theorem same {x y : Slot} (hx : 0 < w x.1) (hs : y.1 = x.1) (h : weight w y ≤ weight w x) :
    y.2.2 ≤ x.2.2 := by
  simp only [weight, hs, div_le_div_iff_of_pos_right hx] at h
  exact_mod_cast (show (y.2.2 : ℝ) ≤ x.2.2 by linarith)

theorem different {x y : Slot} (hy : 0 < w y.1) (hs : y.1 = !x.1)
    (h : weight w y ≤ weight w x) : y.2.2 < other w x := by
  have hl := mul_le_mul_of_nonneg_right h hy.le
  rw [weight_mul w hy, hs] at hl
  have hu := Nat.lt_floor_add_one ((weight w x * w (!x.1) + 1) / 2)
  unfold other
  exact_mod_cast (show (y.2.2 : ℝ) < ⌊(weight w x * w (!x.1) + 1) / 2⌋₊ by linarith)

private theorem cost_le (hw : ∀ i, 0 ≤ w i) {x : Slot} (hx : 0 < w x.1) :
    (cost w x : ℝ) ≤ (w false + w true) * weight w x + 1 := by
  have hother : (other w x : ℝ) ≤ (weight w x * w (!x.1) + 1) / 2 :=
    Nat.floor_le (by have := hw (!x.1); have := weight_pos w hx; positivity)
  have h := weight_mul w hx
  obtain ⟨_ | _, x⟩ := x <;> simp [cost, start, order] at * <;> linarith

private theorem cost_sum (hw : ∀ i, 0 ≤ w i) (xs : List Slot) (hx : ∀ x ∈ xs, 0 < w x.1) :
    ((xs.map (cost w)).sum : ℝ) ≤ (w false + w true) * (xs.map (weight w)).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hx
    have h := add_le_add (cost_le w hw hx.1) (ih hx.2)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one, mul_add]
    linarith

private theorem side_sum (i : Bool) (xs : List (Mode 1)) :
    ((xs.map (i, ·)).map (weight w)).sum = energy xs / w i := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    simp [weight, energy, add_div]

variable (a b : Wedge 1) (ha : w false = Real.sqrt (energy a.val))
    (hb : w true = Real.sqrt (energy b.val))

include ha hb

theorem slots_valid (x : Slot) (hx : x ∈ slots a b) : 0 < w x.1 := by
  have pos (s : List (Mode 1)) (i : Mode 1) (hi : i ∈ s) : 0 < Real.sqrt (energy s) := by
    have hm : 2 * i.2 + 1 ≤ energy s := List.le_sum_of_mem (List.mem_map_of_mem hi)
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  simp only [slots, List.mem_append, List.mem_map, List.mem_reverse] at hx
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [ha]; exact pos _ _ hi
  · rw [hb]; exact pos _ _ hi

theorem slots_weight : ((slots a b).map (weight w)).sum = w false + w true := by
  have he (x : ℕ) : (x : ℝ) / Real.sqrt x = Real.sqrt x := by
    by_cases h : x = 0
    · simp [h]
    · rw [div_eq_iff (by positivity)]
      exact (Real.mul_self_sqrt (by positivity)).symm
  simp only [slots, List.map_append, List.sum_append, side_sum, ha, hb,
    show energy b.val.reverse = energy b.val by simp [energy], he]

theorem slots_cost : (((slots a b).map (cost w)).sum : ℝ) ≤
    (w false + w true) ^ 2 + (w false + w true) := by
  have hp (i : Bool) : 0 ≤ w i := by cases i <;> simp [ha, hb]
  have h := cost_sum w hp _ (slots_valid w a b ha hb)
  rw [slots_weight w a b ha hb, ← pow_two] at h
  refine h.trans (add_le_add_right ?_ _)
  have len (z : Wedge 1) : (z.val.length : ℝ) ≤ Real.sqrt (energy z.val) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast z.length_sq_le
  simpa [slots, ha, hb] using add_le_add (len a) (len b)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Width
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Real Filter

private noncomputable def rate (e : ℕ) : ℝ := log (Fintype.card (Level 1 e)) / sqrt e

noncomputable def entropy : ℝ := sSup (Set.range rate)

private theorem coarse (e : ℕ) : log (Fintype.card (Level 1 e)) ≤ 2 * sqrt e := by
  by_cases h : Fintype.card (Level 1 e) = 0
  · simp [h]
  · apply (log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    simpa using card_level 1 e

private theorem rate_bdd : BddAbove (Set.range rate) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨e, rfl⟩
  by_cases h : e = 0
  · simp [rate, h]
  · exact (div_le_iff₀ (by positivity)).mpr (coarse e)

theorem entropy_pos : 0 < entropy := by
  have h : 1 < Fintype.card (Level 1 8) := by
    have hb := Fintype.card_le_of_injective (bitCode 1) (bitCode 1).injective
    change 2 ≤ Fintype.card (Level 1 8)
    simpa [Fintype.card_fun] using hb
  have hr : 0 < rate 8 := div_pos (log_pos (by exact_mod_cast h)) (by positivity)
  exact hr.trans_le (le_csSup rate_bdd (Set.mem_range_self 8))

theorem entropy_bound (e : ℕ) : log (Fintype.card (Level 1 e)) ≤ entropy * sqrt e := by
  by_cases h : e = 0
  · simpa [h] using coarse e
  · exact (div_le_iff₀ (by positivity)).mp (le_csSup rate_bdd (Set.mem_range_self e))

theorem card_levelLE_exp (e : ℕ) :
    (Fintype.card (LevelLE 1 e) : ℝ) ≤ (e + 1) * exp (entropy * sqrt e) := by
  obtain ⟨g, hg, hb⟩ := largest_level e
  calc
    _ ≤ ((e : ℝ) + 1) * Fintype.card (Level 1 g) := by exact_mod_cast hb
    _ ≤ ((e : ℝ) + 1) * exp (entropy * sqrt g) := by
      gcongr
      exact le_exp_of_log_le (entropy_bound g)
    _ ≤ _ := by have := entropy_pos; gcongr

private theorem negligible (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, C + log (2 * (t ^ 2 + 1)) ≤ ε * t := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * (C + log 4) / ε),
    isLittleO_log_id_atTop.bound (by positivity : 0 < ε / 4)] with t ht hc hl
  rw [div_le_iff₀ hε] at hc
  have h : log (2 * (t ^ 2 + 1)) ≤ log 4 + 2 * log t := by
    calc
      _ ≤ log (4 * t ^ 2) := log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [log_mul (by norm_num) (by positivity), log_pow]; norm_num
  simp only [id_eq, norm_eq_abs, abs_of_nonneg (log_nonneg ht), abs_of_nonneg (by linarith : 0 ≤ t)]
    at hl
  linarith

private theorem entropy_reaches {a : ℝ} (ha : 0 < a) (ha' : a < entropy) :
    ∀ᶠ t : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ t ^ 2 ∧ a * t ≤ log (Fintype.card (Level 1 e)) := by
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := exists_lt_of_lt_csSup (Set.range_nonempty rate) ha'
  have hpos : 0 < rate e := ha.trans he
  have he0 : e ≠ 0 := by rintro rfl; simp [rate] at hpos
  have hs : 0 < sqrt (e : ℝ) := by positivity
  have hrate : rate e * sqrt e = log (Fintype.card (Level 1 e)) := div_mul_cancel₀ _ hs.ne'
  have hn : 0 < Fintype.card (Level 1 e) := by
    by_contra! h
    have : Fintype.card (Level 1 e) = 0 := by omega
    simp [rate, this] at hpos
  filter_upwards [eventually_ge_atTop 0,
    negligible (log (Fintype.card (Level 1 e))) (rate e - a) (sub_pos.mpr he)] with t ht hl
  let m := ⌊t / sqrt e⌋₊
  have hu : (m : ℝ) * sqrt e ≤ t := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hv : t ≤ ((m : ℝ) + 1) * sqrt e := (div_le_iff₀ hs).mp (Nat.lt_floor_add_one _).le
  have hb : (m : ℝ) ^ 2 * e ≤ t ^ 2 := by
    rw [← sq_sqrt (Nat.cast_nonneg e), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hu _
  obtain ⟨g, hg, hdim⟩ := interleave_level m e
  refine ⟨g, le_trans (by exact_mod_cast hg) hb, ?_⟩
  have hng : 0 < Fintype.card (Level 1 g) := by
    have := (pow_pos hn m).trans_le hdim
    exact Nat.pos_of_mul_pos_left this
  have hd : (Fintype.card (Level 1 e) : ℝ) ^ m ≤ 2 * (t ^ 2 + 1) * Fintype.card (Level 1 g) := by
    calc
      _ ≤ 2 * ((m : ℝ) ^ 2 * e + 1) * Fintype.card (Level 1 g) := by exact_mod_cast hdim
      _ ≤ _ := by gcongr
  have hlog := log_le_log (by positivity) hd
  rw [log_pow, log_mul (by positivity) (by positivity)] at hlog
  have hlow : rate e * t ≤ ((m : ℝ) + 1) * log (Fintype.card (Level 1 e)) := by
    rw [← hrate, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv hpos.le
  linarith

theorem entropy_attained {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∃ e : ℕ, (e : ℝ) ≤ t ^ 2 ∧
      (entropy - δ) * t ≤ log (Fintype.card (Level 1 e)) := by
  let a := max (entropy - δ) (entropy / 2)
  have ha : 0 < a := (half_pos entropy_pos).trans_le (le_max_right _ _)
  have hb : a < entropy := max_lt (sub_lt_self _ hδ) (half_lt_self entropy_pos)
  filter_upwards [eventually_ge_atTop 0, entropy_reaches ha hb] with t ht h
  obtain ⟨e, he, hd⟩ := h
  exact ⟨e, he, (mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans hd⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Width

variable (R : Type*) [CommRing R]

def test (a d : ℕ) (y : Mark 1) : R :=
  ∑ f ∈ Finset.range (d + 1), (-1 : R) ^ f * d.choose f * pairing R (.origin, 0, a + f) y

theorem test_origin (a d : ℕ) (y : Mode 1) : test R a d (.origin, y) = 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.origin, y) = 0 := by
    change (if 0 = y.1 then (0 : R) else 0) = _
    simp
  simp [test, he]

private theorem test_infinity (a d : ℕ) (y : Mode 1) (hy : y.2 ≤ a) :
    test R a d (.infinity, y) = if a = y.2 then 1 else 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.infinity, y) =
      if m = y.2 then 1 else 0 := by
    change (if 0 = y.1 then (if m = y.2 then (1 : R) else 0) else 0) = _
    rw [ite_eq_left (Subsingleton.elim _ _)]
  unfold test
  rw [Finset.sum_eq_single 0]
  · simp [he]
  · intro b _ hb
    rw [he, ite_eq_right (by omega), mul_zero]
  · simp

private theorem test_middle (a d : ℕ) (y : Mode 1) (hy : y.2 ≤ d) :
    test R a d (.middle, y) = if d = y.2 then 1 else 0 := by
  have he (m : ℕ) : pairing R (.origin, 0, m) (.middle, y) =
      (-1 : R) ^ y.2 * (m + y.2).choose y.2 := by
    change (if 0 = y.1 then (-1 : R) ^ y.2 * (m + y.2).choose y.2 else 0) = _
    rw [ite_eq_left (Subsingleton.elim _ _)]
  have e : test R a d (.middle, y) = (-1 : R) ^ y.2 * ((-1) ^ d * (a + y.2).choose (d + a)) := by
    unfold test
    rw [← binom_difference, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    have h : (a + f + y.2).choose y.2 = (a + y.2 + f).choose (f + a) := by
      rw [← Nat.choose_symm (by omega : y.2 ≤ a + f + y.2)]
      congr 1 <;> omega
    rw [he, h]
    ring
  rw [e]
  by_cases h : d = y.2
  · rw [h, Nat.add_comm y.2 a, Nat.choose_self, Nat.cast_one, mul_one, ← mul_pow]
    simp
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (by omega : a + y.2 < d + a)]
    simp

def mark (x : Slot) : Mark 1 := (if x.1 then .infinity else .middle, x.2)

private theorem mode_eq (x y : Mode 1) : x = y ↔ x.2 = y.2 :=
  ⟨fun h => congrArg _ h, fun h => Prod.ext (Subsingleton.elim _ _) h⟩

theorem test_pivot (w : Bool → ℝ) (x y : Slot) (hx : 0 < w x.1) (hy : 0 < w y.1)
    (h : weight w y ≤ weight w x) :
    test R (start w x) (order w x) (mark y) = if x = y then 1 else 0 := by
  obtain ⟨_ | _, i⟩ := x <;> obtain ⟨_ | _, j⟩ := y
  · have := same w (y := (false, j)) hx rfl h
    simp [start, order, mark, test_middle _ _ _ _ this, mode_eq]
  · have hl := different w hy rfl h
    simp [start, order, mark, test_infinity _ _ _ _ hl.le, ne_of_gt hl]
  · have hl := different w hy rfl h
    simp [start, order, mark, test_middle _ _ _ _ hl.le, ne_of_gt hl]
  · have := same w (y := (true, j)) hx rfl h
    simp [start, order, mark, test_infinity _ _ _ _ this, mode_eq]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Width
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

variable (R : Type*) [CommRing R] {r : ℕ}

def marks (c : Chart) (x : List (Mode r)) : List (Mark r) := x.map (c, ·)

def fusion (a x b : List (Mode r)) : R :=
  wick (pairing R) (marks .origin a ++ marks .middle x ++ marks .infinity b.reverse)

theorem fusion_reflect (a x b : List (Mode r)) :
    fusion R a x b =
      wick (pairing R) (marks .origin b ++ marks .dual x.reverse ++ marks .infinity a.reverse) := by
  let l := marks .origin a ++ marks .middle x ++ marks .infinity b.reverse
  have he : (l.map reflect).reverse =
      marks .origin b ++ marks .dual x.reverse ++ marks .infinity a.reverse := by
    simp [l, marks, List.map_map, Function.comp_def, reflect, Chart.reflect]
  rw [← he, wick_reverse (pairing_skew R), wick_map]
  simp only [pairing_reflect, neg_neg]
  rfl

private theorem transform (x p : List (Mode r)) :
    ∃ g : Wedge r →₀ R,
      (∀ y ∈ g.support, energy y.val ≤ energy p + energy x ∧
        y.val.length = p.length + x.length) ∧
      ∀ a b : List (Mark r),
        wick (pairing R) (a ++ marks .middle p ++ marks .dual x ++ b) =
          Finsupp.linearCombination R
            (fun y : Wedge r => wick (pairing R) (a ++ marks .middle y.val ++ b)) g := by
  refine substitute_modes (pairing_skew R) (pairing_self R)
    (fun i => (.dual, i)) (fun i => (.middle, i)) (fun i => 2 * i.2 + 1) ?_ x p
  intro z
  refine ⟨Finset.range (z.2 + 1), lower R z.2, fun f => (z.1, f), ?_, pairing_lower R z⟩
  simp only [Finset.mem_range]
  omega

def entry (a b : Wedge r) : (Wedge r →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (fun x => fusion R a.val x.val b.val)

theorem seam (r : ℕ) :
    ∃ S : (Wedge r →₀ R) →ₗ[R] (Wedge r →₀ R),
      (∀ x y : Wedge r, y ∈ (S (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ a b : Wedge r, entry R a b = (entry R b a).comp S := by
  choose g hg he using fun x : Wedge r => transform R x.val.reverse []
  refine ⟨Finsupp.linearCombination R g, ?_, ?_⟩
  · intro x y hy
    simp only [Finsupp.linearCombination_single, one_smul] at hy
    simpa [energy] using hg x y hy
  · intro a b
    apply Finsupp.lhom_ext
    intro x t
    simp only [entry, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
    rw [fusion_reflect]
    simpa only [marks, List.map_nil, List.append_nil, fusion] using
      congrArg (t • ·) (he x (marks .origin b.val) (marks .infinity a.val.reverse))

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

def vac (r : ℕ) : Level r 0 := ⟨⟨[], by simp⟩, rfl⟩

theorem eq_vac {r : ℕ} (x : Level r 0) : x = vac r := by
  apply Subtype.ext
  apply Subtype.ext
  have h := x.2
  cases e : x.val.val with
  | nil => rfl
  | cons i s => simp [e, energy] at h

instance (r : ℕ) : Unique (Level r 0) where
  default := vac r
  uniq := eq_vac

end OAI.LinearAlgebra.MatrixExponent.Sphere
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

def price (μ a z : ℝ) : ℝ := min a (z / μ)

def value (μ a z : ℝ) : ℝ := z * price μ a z - μ * (price μ a z) ^ 2 / 2

section Scalar

variable {μ a y z : ℝ}

theorem price_nonneg (hμ : 0 < μ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    0 ≤ price μ a z := le_min ha (div_nonneg hz hμ.le)

theorem price_le : price μ a z ≤ a := min_le_left _ _

theorem mul_price_le (hμ : 0 < μ) : μ * price μ a z ≤ z := by
  rw [mul_comm]
  exact (le_div_iff₀ hμ).mp (min_le_right _ _)

private theorem first_order (hμ : 0 < μ) {b : ℝ} (hb : b ≤ a) :
    (b - price μ a z) * (z - μ * price μ a z) ≤ 0 := by
  rcases le_total a (z / μ) with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by rw [price, min_eq_left h]; exact hb))
      (sub_nonneg.mpr (mul_price_le hμ))
  · rw [price, min_eq_right h, mul_div_cancel₀ _ hμ.ne', sub_self, mul_zero]

private theorem value_optimal (hμ : 0 < μ) {b : ℝ} (hb : b ≤ a) :
    z * b - μ * b ^ 2 / 2 ≤ value μ a z := by
  unfold value
  nlinarith only [first_order (z := z) hμ hb, mul_nonneg hμ.le (sq_nonneg (b - price μ a z))]

theorem value_nonneg (hμ : 0 < μ) (ha : 0 ≤ a) :
    0 ≤ value μ a z := by simpa using value_optimal (z := z) hμ ha

theorem value_zero (ha : 0 ≤ a) : value μ a 0 = 0 := by
  simp [value, price, ha]

theorem value_close (hμ : 0 < μ) : a * z ≤ value μ a z + μ * a ^ 2 / 2 := by
  linarith only [value_optimal (z := z) hμ (le_refl a)]

theorem value_increment (hμ : 0 < μ) :
    value μ a y ≤ value μ a z + price μ a z * (y - z) + (y - z) ^ 2 / (2 * μ) := by
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (mul_pos zero_lt_two hμ)).mpr
  have h := first_order (z := z) hμ (price_le (μ := μ) (a := a) (z := y))
  unfold value
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hμ.le h,
    sq_nonneg (μ * (price μ a y - price μ a z) - (y - z))]

theorem value_drain (hμ : 0 < μ) (hth : μ * a ≤ y) (hyz : y ≤ z) :
    value μ a y + (z - y) * a ≤ value μ a z := by
  have h (w : ℝ) (hw : μ * a ≤ w) : price μ a w = a :=
    min_eq_left ((le_div_iff₀ hμ).mpr (by rwa [mul_comm]))
  rw [value, value, h y hth, h z (hth.trans hyz)]
  linarith

end Scalar

variable {I : Type*} [Fintype I]

def potential (μ : ℝ) (a : I → ℝ) (z : I → ℕ) : ℝ :=
  ∑ i, value μ (a i) (z i)

variable {μ : ℝ} {a : I → ℝ} {y z : I → ℕ}

theorem potential_nonneg (hμ : 0 < μ) (ha : ∀ i, 0 ≤ a i) : 0 ≤ potential μ a z :=
  Finset.sum_nonneg (fun i _ => value_nonneg hμ (ha i))

theorem potential_zero (ha : ∀ i, 0 ≤ a i) : potential μ a 0 = 0 := by
  simp [potential, value_zero (ha _)]

theorem potential_close (hμ : 0 < μ) :
    ∑ i, a i * z i ≤ potential μ a z + μ * (∑ i, a i ^ 2) / 2 := by
  rw [potential, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => value_close hμ)

theorem potential_increment (hμ : 0 < μ) :
    potential μ a y ≤ potential μ a z + (∑ i, price μ (a i) (z i) * ((y i : ℝ) - z i)) +
      (∑ i, ((y i : ℝ) - z i) ^ 2) / (2 * μ) := by
  rw [potential, potential, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => value_increment hμ)

theorem potential_drain (hμ : 0 < μ) (hyz : ∀ i, y i ≤ z i)
    (hth : ∀ i, y i < z i → μ * a i ≤ y i) :
    potential μ a y + ∑ i, ((z i : ℝ) - y i) * a i ≤ potential μ a z := by
  rw [potential, potential, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rcases (hyz i).eq_or_lt with he | hl
  · simp [he]
  · exact value_drain hμ (hth i hl) (Nat.cast_le.mpr hl.le)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped NNReal

private theorem round_rate {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hp : 0 ≤ p) (h : a * p < b * q) :
    ∃ d n : ℕ, 0 < d ∧ (d : ℝ) * a < n * b ∧ (n : ℝ) * p < d * q := by
  have gap : 0 < q - a / b * p := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hb, mul_comm q]
    exact h
  obtain ⟨d, hd⟩ := exists_nat_gt (p / (q - a / b * p))
  have hd0 : 0 < d := Nat.cast_pos.mp ((div_nonneg hp gap.le).trans_lt hd)
  rw [div_lt_iff₀ gap] at hd
  let n := ⌊(d : ℝ) * (a / b)⌋₊ + 1
  refine ⟨d, n, hd0, ?_, ?_⟩
  · rw [← div_lt_iff₀ hb, mul_div_assoc]
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((d : ℝ) * (a / b))
  · have hn : (n : ℝ) ≤ (d : ℝ) * (a / b) + 1 := by
      simp only [n, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (by positivity)) _
    calc
      _ ≤ ((d : ℝ) * (a / b) + 1) * p := mul_le_mul_of_nonneg_right hn hp
      _ < _ := by linarith

open Spectral

variable {K S I : Type} [Field K] [Fintype S]

private structure Offer (price : I → ℝ) (L : ℝ) where
  good : I
  demand : ℕ
  supply : ℕ
  positive : 0 < demand
  cheaper : (supply : ℝ) * price good < (demand : ℝ) * L

theorem finite_offers (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {L : ℝ}
    (hD : 1 ≤ D)
    (gap : ∀ v : Tensor K S →+* ℝ≥0, Monotone v →
      ∃ i, 1 < v (T i) ∧ Real.log (v D) * p i < Real.log (v (T i)) * L) :
    ∃ (J : Type) (_ : Fintype J) (b : ℕ) (t : J → I) (n : J → ℕ),
      0 < b ∧ (∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * L) ∧
      ∀ v : Tensor K S →+* ℝ≥0, Monotone v → ∃ j, v D ^ b < v (T (t j)) ^ n j := by
  classical
  let U (o : Offer p L) : Set (Tensor K S → ℝ≥0) :=
    {v | v (D ^ o.demand) < v (T o.good ^ o.supply)}
  have ho (o) : IsOpen (U o) := isOpen_lt (continuous_apply _) (continuous_apply _)
  have hu : Spectrum.points (Tensor K S) ⊆ ⋃ o, U o := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, hg⟩ := gap v hv
    have hd' : (1 : ℝ) ≤ v D := by exact_mod_cast (show 1 ≤ v D by simpa using hv hD)
    have hi' : (1 : ℝ) < v (T i) := hi
    obtain ⟨d, n, hd, hdn, hc⟩ :=
      round_rate (Real.log_nonneg hd') (Real.log_pos hi') (hp i) hg
    refine Set.mem_iUnion.mpr ⟨⟨i, d, n, hd, hc⟩, ?_⟩
    change v (D ^ d) < v (T i ^ n)
    rw [map_pow, map_pow, ← NNReal.coe_lt_coe, NNReal.coe_pow, NNReal.coe_pow,
      ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hdn
  obtain ⟨s, hs⟩ := (Spectrum.compact_points Tensor.exists_bound).elim_finite_subcover U ho hu
  let b := ∏ o ∈ s, o.demand
  have hb : 0 < b := Finset.prod_pos fun o _ => o.positive
  have each (j : s) : ∃ m, b = j.val.demand * m :=
    Finset.dvd_prod_of_mem (fun o => o.demand) j.property
  choose m hm using each
  have hm0 (j : s) : 0 < m j := by rw [hm j] at hb; exact Nat.pos_of_mul_pos_left hb
  refine ⟨s, inferInstance, b, fun j => j.val.good, fun j => j.val.supply * m j,
    hb, fun j => ?_, fun v hv => ?_⟩
  · rw [hm j, Nat.cast_mul, Nat.cast_mul, mul_right_comm, mul_right_comm _ (m j : ℝ)]
    exact mul_lt_mul_of_pos_right j.val.cheaper (Nat.cast_pos.mpr (hm0 j))
  · obtain ⟨o, hos, hov⟩ := Set.mem_iUnion₂.mp (hs ⟨v, hv, rfl⟩)
    change v (D ^ o.demand) < v (T o.good ^ o.supply) at hov
    rw [map_pow, map_pow] at hov
    let j : s := ⟨o, hos⟩
    refine ⟨j, ?_⟩
    rw [hm j, pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hov zero_le (hm0 j).ne'

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped NNReal

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S]

def Consistent (T : I → Tensor K S) (p : I → ℝ) (s : Finset I) : Prop :=
  ∃ (d : ℝ) (v : Tensor K S →+* ℝ), 0 ≤ d ∧ Monotone v ∧
    (∀ i, Tensor.values d v (T i) ≤ p i) ∧ ∀ i ∈ s, Tensor.values d v (T i) = p i

private theorem prod_unit_le (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0) (s : Finset I) :
    1 ≤ ∏ i ∈ s, T i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (Tensor.one_le _ (hT i)).trans ?_
    have hh := Tensor.mul_le_mul_left _ _ (T i) ih
    rw [mul_one] at hh
    exact hh

theorem failed_offers (T : I → Tensor K S) (hT : ∀ i, T i ≠ 0)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset I) (hL : 0 < ∑ i ∈ s, p i)
    (hpos : ∀ v : Tensor K S →+* ℝ, Monotone v → ∃ i, 1 < v (T i))
    (hfail : ¬ Consistent T p s) :
    ∃ (J : Type) (_ : Fintype J) (b : ℕ) (t : J → I) (n : J → ℕ),
      0 < b ∧ (∀ j, (n j : ℝ) * p (t j) < (b : ℝ) * (∑ i ∈ s, p i)) ∧
      ∀ v : Tensor K S →+* ℝ≥0, Monotone v →
        ∃ j, v (∏ i ∈ s, T i) ^ b < v (T (t j)) ^ n j := by
  classical
  let D := ∏ i ∈ s, T i
  let L := ∑ i ∈ s, p i
  have hD := prod_unit_le T hT s
  apply finite_offers D T p hp hD
  intro v hv
  let f := NNReal.toRealHom.comp v
  have hf : Monotone f := hv
  change ∃ i, (1 : ℝ) < f (T i) ∧ Real.log (f D) * p i < Real.log (f (T i)) * L
  have hD0 : 0 ≤ Real.log (f D) := Real.log_nonneg (by simpa only [map_one] using hf hD)
  rcases hD0.eq_or_lt with he | hg
  · obtain ⟨i, hi⟩ := hpos f hf
    exact ⟨i, hi, by rw [← he, zero_mul]; exact mul_pos (Real.log_pos hi) hL⟩
  let d := (L / Real.log (f D)) * Real.log 2
  have hd : 0 < d := mul_pos (div_pos hL hg) (Real.log_pos (by norm_num))
  have value i : Tensor.values d f (T i) = Real.log (f (T i)) * L / Real.log (f D) := by
    unfold Tensor.values d
    field_simp
  have ht i : 1 ≤ f (T i) := Tensor.value_one_le hf (hT i)
  have total : ∑ i ∈ s, Tensor.values d f (T i) = ∑ i ∈ s, p i := by
    simp only [value, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← Real.log_prod (fun i _ => (zero_lt_one.trans_le (ht i)).ne'), ← map_prod]
    rw [← div_eq_mul_inv]
    exact mul_div_cancel_left₀ _ hg.ne'
  have bad : ¬ ∀ i, Tensor.values d f (T i) ≤ p i := by
    intro hall
    exact hfail ⟨d, f, hd.le, hf, hall,
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp total⟩
  push Not at bad
  obtain ⟨i, hi⟩ := bad
  rw [value, lt_div_iff₀ hg, mul_comm (p i)] at hi
  have hlog : 0 < Real.log (f (T i)) :=
    pos_of_mul_pos_left ((mul_nonneg hg.le (hp i)).trans_lt hi) hL.le
  exact ⟨i, (Real.log_pos_iff (zero_lt_one.trans_le (ht i)).le).mp hlog, hi⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Stock

open Finset

variable {I J : Type} {S : Type*} [Fintype I] [Fintype J] [CommMonoid S]

def bundle (T : I → S) (z : I → ℕ) : S := ∏ i, T i ^ z i

def total (p : I → ℝ) (z : I → ℕ) : ℝ := ∑ i, (z i : ℝ) * p i

def collect [DecidableEq I] (g : J → I) (n : J → ℕ) (i : I) : ℕ :=
  ∑ j ∈ univ.filter (fun j => g j = i), n j

theorem bundle_add (T : I → S) (x y : I → ℕ) :
    bundle T (fun i => x i + y i) = bundle T x * bundle T y := by
  simp only [bundle, pow_add, prod_mul_distrib]

theorem total_add (p : I → ℝ) (x y : I → ℕ) :
    total p (fun i => x i + y i) = total p x + total p y := by
  simp only [total, Nat.cast_add, add_mul, sum_add_distrib]

theorem bundle_sum (T : I → S) (z : J → I → ℕ) (n : J → ℕ) :
    bundle T (fun i => ∑ j, z j i * n j) = ∏ j, bundle T (z j) ^ n j := by
  simp only [bundle, ← prod_pow_eq_pow_sum, pow_mul, ← prod_pow]
  exact prod_comm

theorem total_sum (p : I → ℝ) (z : J → I → ℕ) (n : J → ℕ) :
    total p (fun i => ∑ j, z j i * n j) = ∑ j, total p (z j) * n j := by
  simp only [total, Nat.cast_sum, Nat.cast_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

variable [DecidableEq I]

theorem bundle_collect (T : I → S) (g : J → I) (n : J → ℕ) :
    bundle T (collect g n) = bundle (T ∘ g) n := by
  rw [bundle, bundle, ← prod_fiberwise univ g]
  apply prod_congr rfl
  intro i _
  rw [collect, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]

theorem total_collect (p : I → ℝ) (g : J → I) (n : J → ℕ) :
    total p (collect g n) = total (p ∘ g) n := by
  rw [total, total, ← sum_fiberwise univ g]
  apply sum_congr rfl
  intro i _
  rw [collect, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]

def copies (u : Finset I) (n : ℕ) (i : I) : ℕ := if i ∈ u then n else 0

theorem bundle_copies (T : I → S) (u : Finset I) (n : ℕ) :
    bundle T (copies u n) = (∏ i ∈ u, T i) ^ n := by
  simp [bundle, copies, apply_ite, prod_pow]

theorem total_copies (p : I → ℝ) (u : Finset I) (n : ℕ) :
    total p (copies u n) = n * ∑ i ∈ u, p i := by
  simp [total, copies, apply_ite, ite_mul, mul_sum]

end OAI.LinearAlgebra.MatrixExponent.Routing.Stock
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Uniform

abbrev length (M h : ℕ) := Nat.log M (2 ^ h)
abbrev spare (M h : ℕ) := (2 ^ h - 1) / M ^ (length M h) + 1
abbrev Words (M h : ℕ) := (Fin (length M h) → Fin M) × Fin (spare M h)

structure ProductChart (M : ℕ) where
  c : Fin (M + 1)
  a : Fin (M + 1)
  b : Fin (M + 1)
  split : Fin M ≃ Fin c.val × (Fin a.val × Fin b.val)

variable {M : ℕ}

instance : Finite (ProductChart M) := by
  let f : ProductChart M → Σ c a b : Fin (M + 1), Fin M ≃ Fin c.val × (Fin a.val × Fin b.val) :=
    fun p => ⟨p.c, p.a, p.b, p.split⟩
  apply Finite.of_injective f
  rintro ⟨c, a, b, e⟩ ⟨c', a', b', e'⟩ h
  cases h
  rfl

def ProductChart.apply (p : ProductChart M) (h : ℕ) :
    Words M h ≃ (Fin (length M h) → Fin p.c.val) ×
      ((Fin (length M h) → Fin p.a.val) × ((Fin (length M h) → Fin p.b.val) × Fin (spare M h))) where
  toFun x := (fun i => (p.split (x.1 i)).1, fun i => (p.split (x.1 i)).2.1,
    fun i => (p.split (x.1 i)).2.2, x.2)
  invFun y := (fun i => p.split.symm (y.1 i, y.2.1 i, y.2.2.1 i), y.2.2.2)
  left_inv x := by simp
  right_inv y := by simp

def digitPerm (p : Equiv.Perm (Fin M)) (h : ℕ) : Equiv.Perm (Words M h) where
  toFun x := (fun i => p (x.1 i), x.2)
  invFun x := (fun i => p.symm (x.1 i), x.2)
  left_inv x := by simp
  right_inv x := by simp

structure NetworkModel (M : ℕ) (G : Type) [Group G] where
  read : ∀ h, Equiv.Perm (Words M h) → G →* Equiv.Perm (Words M h)
  fixed : Equiv.Perm (Fin M) → G
  read_fixed : ∀ h σ p, read h σ (fixed p) = digitPerm p h
  factor : ∀ (p : ProductChart M) (g : G),
    (∀ h σ x, (p.apply h (read h σ g x)).1 = (p.apply h x).1) →
    ∃ u v w : G, g = u * v * w ∧
      (∀ h σ x, (p.apply h (read h σ u x)).1 = (p.apply h x).1 ∧
        (p.apply h (read h σ u x)).2.1 = (p.apply h x).2.1) ∧
      (∀ h σ x, (p.apply h (read h σ v x)).1 = (p.apply h x).1 ∧
        (p.apply h (read h σ v x)).2.2 = (p.apply h x).2.2) ∧
      (∀ h σ x, (p.apply h (read h σ w x)).1 = (p.apply h x).1 ∧
        (p.apply h (read h σ w x)).2.1 = (p.apply h x).2.1)

end OAI.LinearAlgebra.MatrixExponent.Routing.Uniform
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b) (x : Val a) (y : Val b)

private def inflate (s : G.E → Bool) : G.End → Bool :=
  Sum.elim (Sum.elim (bits a x) s) (Sum.elim (bits b y) s)

private theorem joint_one (s : G.E → Bool) (j : G.Joint) :
    G.normalized.vertex x y (G.inflate x y s) (.inr j) = 1 := by
  rcases j with i | j | e
  · change (if bits a x i = bits a x i then 1 else 0) = 1
    simp
  · change (if bits b y j = bits b y j then 1 else 0) = 1
    simp
  · change (if s e = s e then 1 else 0) = 1
    simp

private theorem product_inflate (s : G.E → Bool) :
    ∏ v, G.normalized.vertex x y (G.inflate x y s) v = ∏ v, G.vertex x y s v := by
  rw [Fintype.prod_sum_type]
  have hj : (∏ j : G.Joint, G.normalized.vertex x y (G.inflate x y s) (.inr j)) = 1 :=
    Finset.prod_eq_one (fun j _ => G.joint_one x y s j)
  rw [hj, mul_one]
  rfl

private theorem exists_inflate (z : G.End → Bool)
    (hz : ∏ v, G.normalized.vertex x y z v ≠ 0) :
    ∃ s, G.inflate x y s = z := by
  classical
  have ne (j : G.Joint) := Finset.prod_ne_zero_iff.mp hz (.inr j) (Finset.mem_univ _)
  refine ⟨fun e => z (.inl (.inr e)), funext ?_⟩
  rintro ((i|e)|(j|e))
  · have h := ne (.inl i)
    change (if bits a x i = z (.inl (.inl i)) then (1 : F) else 0) ≠ 0 at h
    simpa [inflate] using h
  · rfl
  · have h := ne (.inr (.inl j))
    change (if z (.inr (.inl j)) = bits b y j then (1 : F) else 0) ≠ 0 at h
    simpa [inflate, eq_comm] using h
  · have h := ne (.inr (.inr e))
    change (if z (.inr (.inr e)) = z (.inl (.inr e)) then (1 : F) else 0) ≠ 0 at h
    simpa [inflate, eq_comm] using h

theorem eval_normalized : G.normalized.eval x y = G.eval x y := by
  classical
  unfold eval
  let _ : DecidableEq G.End := fun _ _ => Classical.propDecidable _
  let e : (G.E → Bool) ↪ (G.End → Bool) := ⟨G.inflate x y,
    fun _ _ h => funext (fun i => congrFun h (.inl (.inr i)))⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · exact Finset.sum_congr rfl (fun s _ => G.product_inflate x y s)
  · intro z _ h
    by_contra hn
    obtain ⟨s, rfl⟩ := G.exists_inflate x y z hn
    exact h (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Finset
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private abbrev Cross := {e : G.E // G.source e ≠ G.target e}
private abbrev Loop (v : G.V) := {e : G.E // G.source e = v ∧ G.target e = v}

private def loopSrc : slots a ⊕ G.Cross → G.V :=
  Sum.elim (fun i => (G.src.symm (.inl i)).1) (fun e => G.source e.val)

private def loopDst : slots b ⊕ G.Cross → G.V :=
  Sum.elim (fun i => (G.dst.symm (.inl i)).1) (fun e => G.target e.val)

private def extendPort {I : Type} (v : G.V) (z : I ⊕ G.Cross → Bool)
    (l : G.Loop v → Bool) : I ⊕ G.E → Bool
  | .inl i => z (.inl i)
  | .inr e => if h : G.source e ≠ G.target e then z (.inr ⟨e, h⟩)
    else if hv : G.source e = v ∧ G.target e = v then l ⟨e, hv⟩ else false

variable [Field F]

private def loopWeight (v : G.V) (x : slots a ⊕ G.Cross → Bool) (y : slots b ⊕ G.Cross → Bool) : F :=
  ∑ l : G.Loop v → Bool, G.weight v (G.extendPort v x l) (G.extendPort v y l)

private theorem loopWeight_local : Local G.loopSrc G.loopDst G.loopWeight := by
  intro v x y x' y' hx hy
  apply sum_congr rfl
  intro l _
  apply G.local_weight
  · rintro (i|e) hi
    · exact hx (.inl i) hi
    · by_cases h : G.source e ≠ G.target e
      · simpa only [extendPort, dite_eq_left h] using hx (.inr ⟨e, h⟩) hi
      · simp only [extendPort, dite_eq_right h]
  · rintro (i|e) hi
    · exact hy (.inl i) hi
    · by_cases h : G.source e ≠ G.target e
      · simpa only [extendPort, dite_eq_left h] using hy (.inr ⟨e, h⟩) hi
      · simp only [extendPort, dite_eq_right h]

abbrev removeLoops : Diagram F a b := ofLocal G.loopSrc G.loopDst G.loopWeight

theorem removeLoops_loopless (e : G.removeLoops.E) : G.removeLoops.source e ≠ G.removeLoops.target e := e.2

theorem arity_removeLoops (v : G.V) : G.removeLoops.arity v ≤ G.arity v := by
  let c : G.Cross ↪ G.E := ⟨Subtype.val, Subtype.val_injective⟩
  let f := ((Function.Embedding.refl (slots a)).sumMap c).sumMap
    ((Function.Embedding.refl (slots b)).sumMap c)
  have same (p : G.removeLoops.End) : G.station (f p) = G.removeLoops.station p := by
    rcases p with (p|p)|(p|p) <;> rfl
  rw [← G.degree, ← G.removeLoops.degree]
  apply Fintype.card_le_of_injective
    (fun p : {p : G.removeLoops.End // G.removeLoops.station p = v} =>
      (⟨f p.val, (same p.val).trans p.property⟩ : {p : G.End // G.station p = v}))
  intro p q hpq
  exact Subtype.ext (f.injective (congrArg Subtype.val hpq))

private def fuse (z : G.Cross → Bool) (l : ∀ v, G.Loop v → Bool) (e : G.E) : Bool :=
  if h : G.source e ≠ G.target e then z ⟨e, h⟩
  else l (G.source e) ⟨e, rfl, (not_ne_iff.mp h).symm⟩

private def split : (G.E → Bool) ≃ (G.Cross → Bool) × (∀ v, G.Loop v → Bool) where
  toFun z := (fun e => z e.val, fun _ e => z e.val)
  invFun p := G.fuse p.1 p.2
  left_inv z := by
    funext e
    by_cases h : G.source e ≠ G.target e <;> simp [fuse, h]
  right_inv p := by
    apply Prod.ext
    · funext e
      simp [fuse, e.property]
    · funext v e
      rcases e with ⟨e, h₁, h₂⟩
      have he : G.source e = G.target e := h₁.trans h₂.symm
      subst v
      simp [fuse, he]

omit [Field F] in
private theorem read_fuse {I : Type} (f : G.E → G.V) (hf : f = G.source ∨ f = G.target)
    (x : I → Bool) (z : G.Cross → Bool) (l : ∀ v, G.Loop v → Bool) (v : G.V) (e : G.E)
    (he : f e = v) :
    G.extendPort v (Sum.elim x z) (l v) (.inr e) = G.fuse z l e := by
  by_cases h : G.source e ≠ G.target e
  · simp [extendPort, fuse, h]
  · have H : G.source e = G.target e := not_ne_iff.mp h
    have h₁ : G.source e = v := by rcases hf with rfl|rfl <;> simpa [H] using he
    have hv : G.source e = v ∧ G.target e = v := ⟨h₁, H.symm.trans h₁⟩
    rw [extendPort, dite_eq_right h, dite_eq_left hv, fuse, dite_eq_right h]
    cases h₁
    rfl

theorem eval_removeLoops : G.removeLoops.eval = G.eval := by
  classical
  let : DecidableEq G.Cross := fun _ _ => Classical.propDecidable _
  funext x y
  rw [eval, eval]
  calc
    (∑ z : G.Cross → Bool, ∏ v, G.removeLoops.vertex x y z v) =
        ∑ z : G.Cross → Bool, ∑ l : ∀ v, G.Loop v → Bool, ∏ v,
          G.weight v (G.extendPort v (Sum.elim (bits a x) z) (l v))
            (G.extendPort v (Sum.elim (bits b y) z) (l v)) := by
      apply sum_congr rfl
      intro z _
      simp only [vertex_ofLocal _ _ _ G.loopWeight_local, loopWeight]
      exact Fintype.prod_sum _
    _ = ∑ z : G.Cross → Bool, ∑ l : ∀ v, G.Loop v → Bool, ∏ v, G.vertex x y (G.fuse z l) v := by
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro l _
      apply prod_congr rfl
      intro v _
      change G.weight v _ _ = G.weight v (Sum.elim (bits a x) (G.fuse z l))
        (Sum.elim (bits b y) (G.fuse z l))
      apply G.local_weight
      · rintro (i|e) hi
        · rfl
        · exact G.read_fuse G.source (.inl rfl) _ z l v e hi
      · rintro (i|e) hi
        · rfl
        · exact G.read_fuse G.target (.inr rfl) _ z l v e hi
    _ = _ := by
      let f (p : (G.Cross → Bool) × (∀ v, G.Loop v → Bool)) :=
        ∏ v, G.vertex x y (G.fuse p.1 p.2) v
      calc
        _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
        _ = _ := Fintype.sum_equiv G.split.symm _ _ (fun _ => rfl)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Finset
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private def order (a : Wire) : slots (word (wd a)) ≃ slots a :=
  Fintype.equivOfCardEq (by rw [card_slots, wd_word, card_slots])

private abbrev relabel (T : Table F) : Table F :=
  ⟨word (wd T.1), word (wd T.2.1),
    fun x y => T.2.2 (reindex (order T.1).symm x) (reindex (order T.2.1).symm y)⟩

abbrev canonical : Diagram F a b where
  V := G.V
  E := G.E
  table v := relabel (G.table v)
  src := (Equiv.sigmaCongrRight fun v => order (G.table v).1).trans G.src
  dst := (Equiv.sigmaCongrRight fun v => order (G.table v).2.1).trans G.dst

theorem source_canonical (e : G.E) : G.canonical.source e = G.source e := rfl
theorem target_canonical (e : G.E) : G.canonical.target e = G.target e := rfl

@[simp] theorem arity_canonical (v : G.V) : G.canonical.arity v = G.arity v := by
  simp only [arity, wd_word]

@[simp] theorem cost_canonical : G.canonical.cost = G.cost := by
  unfold cost
  exact sum_congr rfl fun v _ => congrArg (1 + ·) (G.arity_canonical v)

private theorem recover (a : Wire) (f : slots a → Bool) :
    reindex (order a).symm ((bits (word (wd a))).symm (f ∘ order a)) = (bits a).symm f := by
  apply (bits a).injective
  funext j
  simp [Function.comp_def]

@[simp] theorem vertex_canonical (x : Val a) (y : Val b) (z : G.E → Bool) (v : G.V) :
    G.canonical.vertex x y z v = G.vertex x y z v := by
  apply congrArg₂ (G.table v).2.2
  · exact recover _ (fun i => Sum.elim (bits a x) z (G.src ⟨v, i⟩))
  · exact recover _ (fun i => Sum.elim (bits b y) z (G.dst ⟨v, i⟩))

@[simp] theorem eval_canonical [Field F] : G.canonical.eval = G.eval := by
  funext x y
  unfold eval
  exact sum_congr rfl fun z _ => prod_congr rfl fun v _ => G.vertex_canonical x y z v

variable [Field F] [Fintype F]

private abbrev Shape := {p : Fin 4 × Fin 4 // p.1.val + p.2.val ≤ 3}

private def small (p : Shape) : Finset (Table F) :=
  univ.image (fun f : Val (word p.val.1) → Val (word p.val.2) → F =>
    ⟨word p.val.1, word p.val.2, f⟩)

private theorem small_bound (p : Shape) : (small (F := F) p).card ≤ Fintype.card F ^ 8 := by
  have hv (a : Wire) : Fintype.card (Val a) = 2 ^ wd a := by
    rw [Fintype.card_congr (bits a), Fintype.card_fun, Fintype.card_bool, card_slots]
  refine card_image_le.trans ?_
  simp only [card_univ, Fintype.card_fun, hv, wd_word, ←pow_mul, ←pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p.val.2.val + p.val.1.val ≤ 3)

theorem canonical_palette {u : ℕ} {L : Finset (Table F)} (h : G.Admits u ↑L) :
    (univ.image G.canonical.table).card ≤ L.card + 16 * Fintype.card F ^ 8 := by
  have sub : univ.image G.canonical.table ⊆ L.image relabel ∪ univ.biUnion small := by
    rintro _ hq
    obtain ⟨v, _, rfl⟩ := mem_image.mp hq
    rcases (h v).2 with hs | hl
    · let i := wd (G.table v).1
      let j := wd (G.table v).2.1
      change i + j ≤ 3 at hs
      let p : Shape := ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hs⟩
      refine mem_union_right _ (mem_biUnion.mpr ⟨p, mem_univ _, ?_⟩)
      exact mem_image.mpr ⟨(G.canonical.table v).2.2, mem_univ _, rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ hl)
  have hc : Fintype.card Shape ≤ 16 := by
    simpa using Fintype.card_subtype_le (fun p : Fin 4 × Fin 4 => p.1.val + p.2.val ≤ 3)
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le ?_))
  calc
    _ ≤ ∑ p, (small (F := F) p).card := card_biUnion_le
    _ ≤ ∑ _ : Shape, Fintype.card F ^ 8 := sum_le_sum fun p _ => small_bound p
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (Fintype.card F ^ 8) hc

theorem canonical_normalized {u : ℕ} {L : Finset (Table F)} (h : G.Admits u ↑L) :
    let H := G.normalized.canonical
    H.eval = G.eval ∧ H.cost ≤ 4 * G.cost ∧ (∀ v, H.arity v ≤ max 2 u) ∧
      (∀ e, H.source e ≠ H.target e) ∧
      (univ.image H.table).card ≤ L.card + 16 * Fintype.card F ^ 8 := by
  have hn : G.normalized.Admits (max 2 u) ↑L := G.admits_normalized (le_max_left ..)
    (fun v => ⟨(h v).1.trans (le_max_right ..), (h v).2⟩)
  exact ⟨G.normalized.eval_canonical.trans (funext fun x => funext fun y => G.eval_normalized x y),
    G.normalized.cost_canonical.le.trans G.cost_normalized,
    fun v => (G.normalized.arity_canonical v).le.trans (hn v).1,
    G.normalized_loopless, G.normalized.canonical_palette hn⟩

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)
  (q : ∀ v, Diagram F (G.table v).1 (G.table v).2.1)

private def splice {V A E : Type} {P Q : V → Type} (e : (Σ v, P v) ≃ A ⊕ E) :
    (Σ v, P v ⊕ Q v) ≃ A ⊕ E ⊕ (Σ v, Q v) :=
  (Equiv.sigmaSumDistrib _ _).trans ((e.sumCongr (.refl _)).trans (Equiv.sumAssoc _ _ _))

abbrev plug : Diagram F a b where
  V := Σ v, (q v).V
  E := G.E ⊕ (Σ v, (q v).E)
  table t := (q t.1).table t.2
  src := (Equiv.sigmaAssoc (fun v w => slots ((q v).table w).1)).trans
    ((Equiv.sigmaCongrRight (fun v => (q v).src)).trans (splice G.src))
  dst := (Equiv.sigmaAssoc (fun v w => slots ((q v).table w).2.1)).trans
    ((Equiv.sigmaCongrRight (fun v => (q v).dst)).trans (splice G.dst))

def plugEnd : (Σ v, (q v).End) ≃ (G.plug q).End :=
  (Equiv.sigmaSumDistrib _ _).trans ((splice G.src).sumCongr (splice G.dst))

theorem plugEnd_port (v : G.V) (p : Σ w, (q v).Port w) :
    G.plugEnd q ⟨v, (q v).portEquiv p⟩ = (G.plug q).portEquiv ⟨⟨v, p.1⟩, p.2⟩ := by
  rcases p with ⟨w, i|j⟩ <;> rfl

theorem station_plugEnd (v : G.V) (e : (q v).End) :
    (G.plug q).station (G.plugEnd q ⟨v, e⟩) = ⟨v, (q v).station e⟩ := by
  obtain ⟨p, rfl⟩ := (q v).portEquiv.surjective e
  rw [plugEnd_port, station_port, station_port]

private theorem splice_eval {V A E : Type} {P Q : V → Type} (e : (Σ v, P v) ≃ A ⊕ E)
    (x : A → Bool) (z : E → Bool) (t : ∀ v, Q v → Bool) (v : V) (i : P v ⊕ Q v) :
    Sum.elim x (Sum.elim z (fun p => t p.1 p.2)) (splice e ⟨v, i⟩) =
      Sum.elim (fun j => Sum.elim x z (e ⟨v, j⟩)) (t v) i := by
  cases i with
  | inr _ => rfl
  | inl j =>
    change Sum.elim _ _ (Equiv.sumAssoc _ _ _ (.inl (e ⟨v, j⟩))) = Sum.elim x z (e ⟨v, j⟩)
    cases e ⟨v, j⟩ <;> rfl

private def inputAt (x : Val a) (z : G.E → Bool) (v : G.V) :=
  (bits (G.table v).1).symm (fun i => Sum.elim (bits a x) z (G.src ⟨v, i⟩))

private def outputAt (y : Val b) (z : G.E → Bool) (v : G.V) :=
  (bits (G.table v).2.1).symm (fun i => Sum.elim (bits b y) z (G.dst ⟨v, i⟩))

private def assignments : (G.E → Bool) × (∀ v, (q v).E → Bool) ≃ ((G.plug q).E → Bool) :=
  ((Equiv.refl _).prodCongr (Equiv.piCurry (fun v (_ : (q v).E) => Bool)).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm

private theorem vertex_plug (x : Val a) (y : Val b) (z : G.E → Bool) (t : ∀ v, (q v).E → Bool)
    (v : G.V) (w : (q v).V) :
    (G.plug q).vertex x y (assignments G q (z, t)) ⟨v, w⟩ =
      (q v).vertex (G.inputAt x z v) (G.outputAt y z v) (t v) w := by
  unfold vertex inputAt outputAt
  simp only [Equiv.apply_symm_apply]
  apply congrArg₂ ((q v).table w).2.2
  · exact congrArg (bits ((q v).table w).1).symm
      (funext fun i => splice_eval G.src (bits a x) z t v ((q v).src ⟨w, i⟩))
  · exact congrArg (bits ((q v).table w).2.1).symm
      (funext fun i => splice_eval G.dst (bits b y) z t v ((q v).dst ⟨w, i⟩))

theorem eval_plug [Field F] (hf : ∀ v, (q v).eval = (G.table v).2.2) :
    (G.plug q).eval = G.eval := by
  classical
  funext x y
  unfold eval
  trans ∑ u, ∏ v, (G.plug q).vertex x y (assignments G q u) v
  · symm
    refine ((assignments G q).sum_comp (fun z => ∏ v, (G.plug q).vertex x y z v)).trans ?_
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  have he (v : G.V) : G.vertex x y z v =
      ∑ t, ∏ w, (q v).vertex (G.inputAt x z v) (G.outputAt y z v) t w :=
    congrFun (congrFun (hf v).symm _) _
  simp only [he, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w _ => vertex_plug G q x y z t v w

end OAI.LinearAlgebra.MatrixExponent.Diagram
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

structure Input (F : Type) (x y : Wire) (h D T R g : ℕ) (W : ℝ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ adj q.1)
  loopless : ∀ e, diagram.source e ≠ diagram.target e
  positive : ∀ v, 0 < diagram.arity v
  width : ∀ v w, R ∣ Fintype.card {e // diagram.source e = v ∧ diagram.target e = w}
  mobile : diagram.V → Prop
  ext : ∀ q, ¬mobile (portEnd diagram q)
  occupied : (univ.image place).card * D * T ≤ W
  immobile : Fintype.card {v // ¬mobile v} * D * T ≤ W
  count : ∀ p, Fintype.card {v // place v = p} ≤ 100 * D
  mass : ∀ p, push place (fun v => (diagram.arity v : ℝ)) p ≤ 100 * (D : ℝ) * T
  squares : (∑ v, (diagram.arity v : ℝ) ^ 2) ≤ W * T

  ranks : Option ((diagram.V → ℕ) × (V → ℕ)) := none

instance proofInstance010_1 : ProjectionType (@Input.fv) := @Input.fv

structure LocalTerm (F : Type) (x y : Wire) (h u : ℕ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  freeze : Freeze diagram
  frame : freeze.Frame V h
  one : Function.Injective frame.place
  width : ∀ v w, u ∣ Fintype.card {e // diagram.source e = v ∧ diagram.target e = w}
  charge : diagram.V → ℝ
  cover : ∀ v, diagram.arity v ≤ charge v
  floor : ∀ v, u ≤ charge v

instance proofInstance010_2 : ProjectionType (@LocalTerm.fv) := @LocalTerm.fv

variable {F : Type} {x y : Wire} {h D T R g u : ℕ} {W : ℝ}

structure Concentrated (P : Input F x y h D T R g W) (Q : LocalTerm F x y h u)
    (C d ℓ : ℕ) : Prop where
  cells : Fintype.card Q.V ≤ D ^ C * Fintype.card P.V
  coreDegree : ∀ v, (Q.frame.C v).card ≤ C
  fullDegree : ∀ v, (Q.frame.N v).card ≤ D ^ C
  frozenCount : Fintype.card Q.freeze.Fixed * D * T ≤ C * W
  frozenMax : ∀ v : Q.freeze.Fixed, Q.charge v.val ≤ (C : ℝ) * D * T
  frozenSquare : (∑ v : Q.freeze.Fixed, Q.charge v.val ^ 2) ≤ C * W * T
  coreMax : ∀ v : Q.freeze.Core, Q.charge v.val * (D : ℝ) ^ ℓ ≤ T
  coreSum : (∑ v : Q.freeze.Core, Q.charge v.val) ≤ C * W * (1 + (d : ℝ)) ^ 2

def LocalExpansion [Field F] (P : Input F x y h D T R g W) (u C d ℓ A : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ 2 ^ (A * (1 + Nat.clog 2 (T + 1)) * (univ.image P.place).card) ∧
    (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = P.diagram.eval x y) ∧
    ∀ i, Concentrated P (Q i) C d ℓ

end OAI.LinearAlgebra.MatrixExponent.Rounds

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Filter

def LocalLaw (k : Type) [Field k] (ℓ : ℕ) : Prop :=
  ∀ g : ℕ, 0 < g → ∃ C : ℕ, ∀ᶠ d : ℕ in atTop,
    let D := 2 ^ d
    ∃ (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L),
      ∀ᶠ T : ℕ in atTop, ∃ R : ℕ, 0 < R ∧ R * D ^ 2 ≤ T ∧
        ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
          A * (1 + T) ^ A ≤ Fintype.card K → ∀ u : ℕ, 0 < u → u * D ^ C ≤ T →
          ∀ (x y : Wire) (h : ℕ) (W : ℝ) (P : Input K x y h D T R g W), LocalExpansion P u C d ℓ A

end OAI.LinearAlgebra.MatrixExponent.Rounds
end
end
