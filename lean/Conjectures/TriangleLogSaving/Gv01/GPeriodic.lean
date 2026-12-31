import Conjectures.TriangleLogSaving.Gv01.GWheel
import Mathlib.Tactic.Ring

namespace GV01

private def walk (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^p * walk p n + 1

private theorem shift_one (a : ℕ) : Nat.shiftLeft 1 a = 2^a := by
  change 1 <<< a = 2^a
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem bitRun_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    bitRun p n = walk p n := by
  have he : 2^(p*n) = walk p n * (2^p-1) + 1 := by
    induction n with
    | zero => simp [walk]
    | succ n ih =>
      rw [Nat.mul_succ, Nat.pow_add, ih, walk]
      calc
        _ = (2^p * walk p n) * (2^p-1) + 2^p := by ring
        _ = _ := by
          rw [Nat.add_mul, Nat.one_mul]
          have := Nat.two_pow_pos p
          omega
  unfold bitRun
  rw [shift_one, shift_one]
  change (2^(p*n)-1)/(2^p-1) = _
  rw [he, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hp.ne'))

private theorem walk_test {p j : ℕ} (hj : j < p) (n i : ℕ) (hi : i < p*n) :
    (2^j * walk p n).testBit i = true ↔ i % p = j := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have he : 2^j * walk p (n+1) = 2^p * (2^j * walk p n) + 2^j := by
      rw [walk]
      ring
    rw [he, Nat.testBit_two_pow_mul_add _ (Nat.pow_lt_pow_right (by decide : 1 < 2) hj)]
    split
    next h => rw [Nat.testBit_two_pow, decide_eq_true_eq, Nat.mod_eq_of_lt h, eq_comm]
    next h =>
      rw [Nat.mul_succ] at hi
      rw [ih (i-p) (by omega), ← Nat.mod_eq_sub_mod (by omega : i ≥ p)]

theorem mask_test {p j L i : ℕ} (hj : j < p) (hi : i < L) :
    (mask j L p).testBit i = true ↔ i % p = j := by
  have hp : 0 < p := by omega
  change (bitRun p (L/p+1) <<< j).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, bitRun_eq hp, Nat.mul_comm]
  apply walk_test hj
  rw [Nat.mul_succ]
  have := Nat.mod_add_div L p
  have := Nat.mod_lt L hp
  omega

theorem mark_test {off : ℕ → ℕ} {L i : ℕ} {ps : List ℕ}
    (ho : ∀ p ∈ ps, off p < p) (hi : i < L) :
    (mark off L ps).testBit i = true ↔ ∃ p ∈ ps, i % p = off p := by
  induction ps with
  | nil => simp [mark]
  | cons p ps ih =>
    change (mask (off p) L p ||| mark off L ps).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, mask_test (ho p (by simp)) hi,
      ih (fun q hq => ho q (List.mem_cons_of_mem _ hq))]
    simp

theorem sift_lt (off : ℕ → ℕ) (L : ℕ) : sift off L < 2^L := by
  unfold sift
  rw [shift_one]
  change 2^L - 1 - mark off L wheel % 2^L < 2^L
  have := Nat.two_pow_pos L
  omega

theorem sift_test {off : ℕ → ℕ} {L i : ℕ}
    (ho : ∀ p ∈ wheel, off p < p) (hi : i < L) :
    (sift off L).testBit i = true ↔ ¬∃ p ∈ wheel, i % p = off p := by
  unfold sift
  rw [shift_one]
  change (2^L - 1 - mark off L wheel % 2^L).testBit i = true ↔ _
  rw [Nat.sub_sub, Nat.add_comm 1,
    Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.testBit_mod_two_pow, ← mark_test ho hi]
  simp [hi]

end GV01
