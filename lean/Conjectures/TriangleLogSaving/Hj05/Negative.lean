import Conjectures.TriangleLogSaving.Hj05.WireBase
import Conjectures.TriangleLogSaving.Hj05.CodeTable
import Conjectures.TriangleLogSaving.Hj05.DataP
import Conjectures.TriangleLogSaving.Hj05.DataQ

namespace H5

private def cellN (a i : ℕ) : Bool :=
  let b := if i = a then 127 else i
  fastBad (available dataP dataQ (joint fastCol a b 127) 1534634) == 0


-- Pair a row of length a+1 with the one of length 127-a.
-- The unpaired row 63 has length 64.
private def checkN (j : ℕ) : Bool :=
  let a := j / 128
  let i := j % 128
  if i ≤ a then cellN a i else cellN (126-a) (i-(a+1))

private def blockN (t : ℕ) : ℕ → Bool
  | 0 => true
  | u+1 => blockN t u && checkN (64*t+u)

private theorem blockN_ok (t u : ℕ) (h : blockN t u = true) (i : ℕ) (hi : i < u) :
    checkN (64*t+i) = true := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [blockN, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact ih h.1 hlt
    · exact h.2

private def passedN (t : ℕ) : Prop :=
  ∀ j : ℕ, j < 64*t → checkN j = true

private theorem stepN (t : ℕ) (ht : passedN t) (h : blockN t 64 = true) :
    passedN (t+1) := by
  intro j hj
  by_cases hl : j < 64*t
  · exact ht j hl
  · have hc := blockN_ok t 64 h (j-64*t) (by omega)
    rwa [Nat.add_sub_of_le (by omega : 64*t ≤ j)] at hc

private theorem zeroN : passedN 0 := by
  intro j hj
  omega

set_option maxRecDepth 4096 in
private theorem passN1 : passedN 1 :=
  stepN 0 zeroN (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN2 : passedN 2 :=
  stepN 1 passN1 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN3 : passedN 3 :=
  stepN 2 passN2 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN4 : passedN 4 :=
  stepN 3 passN3 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN5 : passedN 5 :=
  stepN 4 passN4 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN6 : passedN 6 :=
  stepN 5 passN5 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN7 : passedN 7 :=
  stepN 6 passN6 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN8 : passedN 8 :=
  stepN 7 passN7 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN9 : passedN 9 :=
  stepN 8 passN8 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN10 : passedN 10 :=
  stepN 9 passN9 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN11 : passedN 11 :=
  stepN 10 passN10 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN12 : passedN 12 :=
  stepN 11 passN11 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN13 : passedN 13 :=
  stepN 12 passN12 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN14 : passedN 14 :=
  stepN 13 passN13 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN15 : passedN 15 :=
  stepN 14 passN14 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN16 : passedN 16 :=
  stepN 15 passN15 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN17 : passedN 17 :=
  stepN 16 passN16 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN18 : passedN 18 :=
  stepN 17 passN17 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN19 : passedN 19 :=
  stepN 18 passN18 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN20 : passedN 20 :=
  stepN 19 passN19 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN21 : passedN 21 :=
  stepN 20 passN20 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN22 : passedN 22 :=
  stepN 21 passN21 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN23 : passedN 23 :=
  stepN 22 passN22 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN24 : passedN 24 :=
  stepN 23 passN23 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN25 : passedN 25 :=
  stepN 24 passN24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN26 : passedN 26 :=
  stepN 25 passN25 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN27 : passedN 27 :=
  stepN 26 passN26 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN28 : passedN 28 :=
  stepN 27 passN27 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN29 : passedN 29 :=
  stepN 28 passN28 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN30 : passedN 30 :=
  stepN 29 passN29 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN31 : passedN 31 :=
  stepN 30 passN30 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN32 : passedN 32 :=
  stepN 31 passN31 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN33 : passedN 33 :=
  stepN 32 passN32 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN34 : passedN 34 :=
  stepN 33 passN33 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN35 : passedN 35 :=
  stepN 34 passN34 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN36 : passedN 36 :=
  stepN 35 passN35 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN37 : passedN 37 :=
  stepN 36 passN36 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN38 : passedN 38 :=
  stepN 37 passN37 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN39 : passedN 39 :=
  stepN 38 passN38 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN40 : passedN 40 :=
  stepN 39 passN39 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN41 : passedN 41 :=
  stepN 40 passN40 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN42 : passedN 42 :=
  stepN 41 passN41 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN43 : passedN 43 :=
  stepN 42 passN42 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN44 : passedN 44 :=
  stepN 43 passN43 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN45 : passedN 45 :=
  stepN 44 passN44 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN46 : passedN 46 :=
  stepN 45 passN45 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN47 : passedN 47 :=
  stepN 46 passN46 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN48 : passedN 48 :=
  stepN 47 passN47 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN49 : passedN 49 :=
  stepN 48 passN48 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN50 : passedN 50 :=
  stepN 49 passN49 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN51 : passedN 51 :=
  stepN 50 passN50 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN52 : passedN 52 :=
  stepN 51 passN51 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN53 : passedN 53 :=
  stepN 52 passN52 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN54 : passedN 54 :=
  stepN 53 passN53 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN55 : passedN 55 :=
  stepN 54 passN54 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN56 : passedN 56 :=
  stepN 55 passN55 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN57 : passedN 57 :=
  stepN 56 passN56 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN58 : passedN 58 :=
  stepN 57 passN57 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN59 : passedN 59 :=
  stepN 58 passN58 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN60 : passedN 60 :=
  stepN 59 passN59 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN61 : passedN 61 :=
  stepN 60 passN60 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN62 : passedN 62 :=
  stepN 61 passN61 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN63 : passedN 63 :=
  stepN 62 passN62 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN64 : passedN 64 :=
  stepN 63 passN63 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN65 : passedN 65 :=
  stepN 64 passN64 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN66 : passedN 66 :=
  stepN 65 passN65 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN67 : passedN 67 :=
  stepN 66 passN66 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN68 : passedN 68 :=
  stepN 67 passN67 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN69 : passedN 69 :=
  stepN 68 passN68 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN70 : passedN 70 :=
  stepN 69 passN69 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN71 : passedN 71 :=
  stepN 70 passN70 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN72 : passedN 72 :=
  stepN 71 passN71 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN73 : passedN 73 :=
  stepN 72 passN72 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN74 : passedN 74 :=
  stepN 73 passN73 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN75 : passedN 75 :=
  stepN 74 passN74 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN76 : passedN 76 :=
  stepN 75 passN75 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN77 : passedN 77 :=
  stepN 76 passN76 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN78 : passedN 78 :=
  stepN 77 passN77 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN79 : passedN 79 :=
  stepN 78 passN78 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN80 : passedN 80 :=
  stepN 79 passN79 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN81 : passedN 81 :=
  stepN 80 passN80 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN82 : passedN 82 :=
  stepN 81 passN81 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN83 : passedN 83 :=
  stepN 82 passN82 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN84 : passedN 84 :=
  stepN 83 passN83 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN85 : passedN 85 :=
  stepN 84 passN84 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN86 : passedN 86 :=
  stepN 85 passN85 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN87 : passedN 87 :=
  stepN 86 passN86 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN88 : passedN 88 :=
  stepN 87 passN87 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN89 : passedN 89 :=
  stepN 88 passN88 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN90 : passedN 90 :=
  stepN 89 passN89 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN91 : passedN 91 :=
  stepN 90 passN90 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN92 : passedN 92 :=
  stepN 91 passN91 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN93 : passedN 93 :=
  stepN 92 passN92 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN94 : passedN 94 :=
  stepN 93 passN93 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN95 : passedN 95 :=
  stepN 94 passN94 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN96 : passedN 96 :=
  stepN 95 passN95 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN97 : passedN 97 :=
  stepN 96 passN96 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN98 : passedN 98 :=
  stepN 97 passN97 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN99 : passedN 99 :=
  stepN 98 passN98 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN100 : passedN 100 :=
  stepN 99 passN99 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN101 : passedN 101 :=
  stepN 100 passN100 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN102 : passedN 102 :=
  stepN 101 passN101 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN103 : passedN 103 :=
  stepN 102 passN102 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN104 : passedN 104 :=
  stepN 103 passN103 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN105 : passedN 105 :=
  stepN 104 passN104 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN106 : passedN 106 :=
  stepN 105 passN105 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN107 : passedN 107 :=
  stepN 106 passN106 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN108 : passedN 108 :=
  stepN 107 passN107 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN109 : passedN 109 :=
  stepN 108 passN108 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN110 : passedN 110 :=
  stepN 109 passN109 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN111 : passedN 111 :=
  stepN 110 passN110 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN112 : passedN 112 :=
  stepN 111 passN111 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN113 : passedN 113 :=
  stepN 112 passN112 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN114 : passedN 114 :=
  stepN 113 passN113 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN115 : passedN 115 :=
  stepN 114 passN114 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN116 : passedN 116 :=
  stepN 115 passN115 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN117 : passedN 117 :=
  stepN 116 passN116 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN118 : passedN 118 :=
  stepN 117 passN117 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN119 : passedN 119 :=
  stepN 118 passN118 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN120 : passedN 120 :=
  stepN 119 passN119 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN121 : passedN 121 :=
  stepN 120 passN120 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN122 : passedN 122 :=
  stepN 121 passN121 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN123 : passedN 123 :=
  stepN 122 passN122 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN124 : passedN 124 :=
  stepN 123 passN123 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN125 : passedN 125 :=
  stepN 124 passN124 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN126 : passedN 126 :=
  stepN 125 passN125 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem passN127 : passedN 127 :=
  stepN 126 passN126 (by decide +kernel)


private theorem checkedN (a i : ℕ) (ha : a < 127) (hi : i ≤ a) : cellN a i = true := by
  by_cases hb : a ≤ 63
  · have h := passN127 (128*a+i) (by omega)
    have h₁ : (128*a+i)/128 = a := by omega
    have h₂ : (128*a+i) % 128 = i := by omega
    simpa only [checkN, h₁, h₂, ite_eq_left hi] using h
  · let x := 126-a
    let k := 128*x+(x+1+i)
    have hx : x ≤ 62 := by unfold x; omega
    have hl : x+1+i < 128 := by unfold x; omega
    have h := passN127 k (by unfold k; omega)
    have h₁ : k/128 = x := by unfold k; omega
    have h₂ : k % 128 = x+1+i := by unfold k; omega
    have he : 126-x = a := by unfold x; omega
    have hgt : ¬ x+1+i ≤ x := by omega
    simpa only [checkN, h₁, h₂, ite_eq_right hgt, he, Nat.add_sub_cancel_left] using h

theorem negative : ∀ a b, pair a b →
    fastBad (available dataP dataQ (joint fastCol a b 127) 1534634) = 0 := by
  intro a b hab
  rcases hab with ⟨ha,hb|rfl⟩
  · have h := checkedN a b ha (Nat.le_of_lt hb)
    rw [cellN, ite_eq_right (Nat.ne_of_lt hb)] at h
    exact eq_of_beq h
  · have h := checkedN a a ha le_rfl
    rw [cellN, ite_eq_left rfl] at h
    exact eq_of_beq h

end H5
