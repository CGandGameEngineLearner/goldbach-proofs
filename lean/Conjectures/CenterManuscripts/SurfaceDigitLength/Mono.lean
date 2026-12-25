import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.IntDesc

/-!
Discrete monotonicity along a reduced word (manuscript Lemma growth25, the integer version
without derivatives): comparing the orbit at two consecutive integers `T` and `T + 1`.
Every coordinate is nondecreasing, and every coordinate that has been changed grows at
least by the ratio `Num / Den`, where `Num = K' - A'` and `Den = K + A`.
-/

namespace SurfaceDigitLength

open SurfaceCore

/-- The error term `1 + |a| + |b| + |c| + (s0 + s1 + s2)`. -/
def Aerr (a b c : ℤ) (s : Fin 3 → ℤ) : ℤ := 1 + |a| + |b| + |c| + (s 0 + s 1 + s 2)

lemma hold_of {K a b c : ℤ} {s : Fin 3 → ℤ} (hG : GrowthHyp K a b c s) {i : Fin 3}
    {w : List (Fin 3)} (hred : Reduced (i :: w)) :
    act K a b c w s i ≤ oth (act K a b c w s) i ∨ act K a b c w s i ≤ s 0 + s 1 + s 2 := by
  have hinv := forward_growth K a b c s hG w (reduced_tail hred)
  cases w with
  | nil =>
    right
    have h0 := hG.pos 0; have h1 := hG.pos 1; have h2 := hG.pos 2
    show s i ≤ _
    fin_cases i <;> simp <;> linarith
  | cons j w' =>
    left
    have hij : i ≠ j := by
      have := hred 0 (by simp)
      simpa using this
    have h1 := (hinv.2 j w' rfl).1 i hij
    have h2 := le_oth _ hinv.1 i j (Ne.symm hij)
    linarith

lemma oth_mono {p q : Fin 3 → ℤ} (hp : ∀ j, 1 ≤ p j) (hpq : ∀ j, p j ≤ q j) (i : Fin 3) :
    oth p i ≤ oth q i := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  have g0 := hpq 0; have g1 := hpq 1; have g2 := hpq 2
  fin_cases i <;> simp [oth] <;>
    exact mul_le_mul (by assumption) (by assumption) (by linarith) (by linarith)

/-- Monotonicity and ratio growth along a reduced word. -/
theorem mono_word {K a b c K' a' b' c' : ℤ} {s s' : Fin 3 → ℤ}
    (hG : GrowthHyp K a b c s) (hG' : GrowthHyp K' a' b' c' s')
    (hs : ∀ j, s j ≤ s' j)
    (hND : K + Aerr a b c s ≤ K' - Aerr a' b' c' s') :
    ∀ w : List (Fin 3), Reduced w → ∀ j : Fin 3,
      act K a b c w s j ≤ act K' a' b' c' w s' j ∧
      (j ∈ w → (K' - Aerr a' b' c' s') * act K a b c w s j ≤
        (K + Aerr a b c s) * act K' a' b' c' w s' j) := by
  intro w
  induction w with
  | nil =>
    intro _ j
    exact ⟨hs j, fun h => by simp at h⟩
  | cons i w ih =>
    intro hred j
    have IH := ih (reduced_tail hred)
    set q := act K a b c w s with hq
    set q' := act K' a' b' c' w s' with hq'
    set Num := K' - Aerr a' b' c' s' with hNum
    set Den := K + Aerr a b c s with hDen
    have hinv := forward_growth K a b c s hG w (reduced_tail hred)
    have hinv' := forward_growth K' a' b' c' s' hG' w (reduced_tail hred)
    have hpos := hinv.1
    have hpos' := hinv'.1
    have hle : ∀ j, q j ≤ q' j := fun j => (IH j).1
    by_cases hji : j = i
    · subst hji
      rw [act_cons, act_cons, vieta_self, vieta_self]
      set O := oth q j
      set O' := oth q' j
      have hO1 : 1 ≤ O := oth_ge_one q hpos j
      have hOO : O ≤ O' := oth_mono hpos hle j
      have hl := lin_abs_le a b c j
      have hl' := lin_abs_le a' b' c' j
      have hqj := hpos j
      have hhold := hold_of hG' hred
      have s0 := hG'.pos 0; have s1 := hG'.pos 1; have s2 := hG'.pos 2
      have t0 := hG.pos 0; have t1 := hG.pos 1; have t2 := hG.pos 2
      have hO'1 : 1 ≤ O' := le_trans hO1 hOO
      have la := neg_abs_le (lin a b c j)
      have la' := neg_abs_le (lin a' b' c' j)
      have la2 := le_abs_self (lin a b c j)
      have hA : Aerr a b c s = 1 + |a| + |b| + |c| + (s 0 + s 1 + s 2) := rfl
      have hA' : Aerr a' b' c' s' = 1 + |a'| + |b'| + |c'| + (s' 0 + s' 1 + s' 2) := rfl
      have hK : 0 < K := by
        have := hG.big; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
      -- upper bound at T
      have hup : K * O + lin a b c j - q j ≤ Den * O := by
        have : |lin a b c j| ≤ (|a| + |b| + |c|) * O :=
          hl.trans (le_mul_of_one_le_right (by positivity) hO1)
        have e : Den * O = K * O + (1 + |a| + |b| + |c| + (s 0 + s 1 + s 2)) * O := by
          rw [hDen, hA]; ring
        have h3 : 0 ≤ (1 + (s 0 + s 1 + s 2)) * O := by
          apply mul_nonneg <;> linarith
        rw [e]; nlinarith
      -- lower bound at T + 1
      have hlow : Num * O' ≤ K' * O' + lin a' b' c' j - q' j := by
        have h1 : |lin a' b' c' j| ≤ (|a'| + |b'| + |c'|) * O' :=
          hl'.trans (le_mul_of_one_le_right (by positivity) hO'1)
        have h2 : q' j ≤ (1 + (s' 0 + s' 1 + s' 2)) * O' := by
          rcases hhold with h | h
          · have : (1 : ℤ) * O' ≤ (1 + (s' 0 + s' 1 + s' 2)) * O' :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            linarith
          · have : (1 + (s' 0 + s' 1 + s' 2)) * 1 ≤ (1 + (s' 0 + s' 1 + s' 2)) * O' :=
              mul_le_mul_of_nonneg_left hO'1 (by linarith)
            linarith
        have e : Num * O' = K' * O' - (|a'| + |b'| + |c'|) * O'
            - (1 + (s' 0 + s' 1 + s' 2)) * O' := by
          rw [hNum, hA']; ring
        rw [e]; linarith
      have hDen0 : 0 < Den := by rw [hDen, hA]; positivity
      have hNum0 : 0 < Num := lt_of_lt_of_le hDen0 hND
      have hR1 : 1 ≤ K * O + lin a b c j - q j := by
        have := (forward_growth K a b c s hG (j :: w) hred).1 j
        rwa [act_cons, vieta_self] at this
      have hratio : Num * (K * O + lin a b c j - q j) ≤ Den * (K' * O' + lin a' b' c' j - q' j) := by
        have m1 : Num * (K * O + lin a b c j - q j) ≤ Num * (Den * O) :=
          mul_le_mul_of_nonneg_left hup hNum0.le
        have m2 : Den * (Num * O) ≤ Den * (Num * O') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOO hNum0.le) hDen0.le
        have m3 : Den * (Num * O') ≤ Den * (K' * O' + lin a' b' c' j - q' j) :=
          mul_le_mul_of_nonneg_left hlow hDen0.le
        have : Num * (Den * O) = Den * (Num * O) := by ring
        linarith
      refine ⟨?_, fun _ => hratio⟩
      have m4 : Den * (K * O + lin a b c j - q j) ≤ Num * (K * O + lin a b c j - q j) :=
        mul_le_mul_of_nonneg_right hND (by linarith)
      have m5 : Den * (K * O + lin a b c j - q j) ≤ Den * (K' * O' + lin a' b' c' j - q' j) := by
        linarith
      exact le_of_mul_le_mul_left m5 hDen0
    · rw [act_cons, act_cons, vieta_ne K a b c i j hji, vieta_ne K' a' b' c' i j hji]
      refine ⟨hle j, fun hmem => ?_⟩
      have : j ∈ w := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hji
        · exact h
      exact (IH j).2 this

/-- Coordinates not touched by the word stay at the seed. -/
lemma act_not_mem {K a b c : ℤ} {s : Fin 3 → ℤ} (w : List (Fin 3)) (j : Fin 3) (hj : j ∉ w) :
    act K a b c w s j = s j := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [act_cons]
    have h1 : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
    have h2 : j ∉ w := fun h => hj (List.mem_cons_of_mem i h)
    rw [vieta_ne K a b c i j h1, ih h2]

/-- A coordinate touched by the word is at least `Ks`. -/
lemma act_mem_ge {K a b c : ℤ} {s : Fin 3 → ℤ} (hG : GrowthHyp K a b c s) (w : List (Fin 3))
    (hred : Reduced w) (j : Fin 3) (hj : j ∈ w) : Ks K a b c s ≤ act K a b c w s j := by
  induction w with
  | nil => simp at hj
  | cons i w ih =>
    have hinv := forward_growth K a b c s hG (i :: w) hred
    by_cases hji : j = i
    · subst hji
      have h1 := (hinv.2 j w rfl).2.1
      have h2 := oth_ge_one _ hinv.1 j
      have hk : 6 < Ks K a b c s := by
        have := hG.big
        simp only [Ks]
        have := hG.pos 0; have := hG.pos 1; have := hG.pos 2
        linarith
      nlinarith
    · have hm : j ∈ w := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h hji
        · exact h
      rw [act_cons, vieta_ne K a b c i j hji]
      exact ih (reduced_tail hred) hm

end SurfaceDigitLength
