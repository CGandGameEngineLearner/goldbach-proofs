import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.Statement

/-!
Module B, part 1 (forward growth along reduced words, manuscript Lemma orbit25, second half),
over the integers. Only uses the inequality (growth24) at the given integer and positivity
of the seed; no threshold on `T`.
-/

namespace SurfaceDigitLength

open SurfaceCore

/-- Product of the two coordinates other than `i`. -/
def oth (p : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then p 1 * p 2 else if i = 1 then p 0 * p 2 else p 0 * p 1

/-- The linear coefficient attached to coordinate `i`. -/
def lin (a b c : ℤ) (i : Fin 3) : ℤ := if i = 0 then a else if i = 1 then b else c

lemma vieta_self (K a b c : ℤ) (i : Fin 3) (p : Fin 3 → ℤ) :
    vieta K a b c i p i = K * oth p i + lin a b c i - p i := by
  fin_cases i <;> simp [vieta, oth, lin] <;> ring

lemma vieta_ne (K a b c : ℤ) (i j : Fin 3) (h : j ≠ i) (p : Fin 3 → ℤ) :
    vieta K a b c i p j = p j := by
  simp [vieta, h]

lemma oth_vieta (K a b c : ℤ) (i : Fin 3) (p : Fin 3 → ℤ) :
    oth (vieta K a b c i p) i = oth p i := by
  fin_cases i <;> simp [vieta, oth]

lemma vieta_vieta {R : Type*} [CommRing R] (K a b c : R) (i : Fin 3) (p : Fin 3 → R) :
    vieta K a b c i (vieta K a b c i p) = p := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [vieta]

lemma act_cons {R : Type*} [CommRing R] (K a b c : R) (i : Fin 3) (w : List (Fin 3))
    (p : Fin 3 → R) : act K a b c (i :: w) p = vieta K a b c i (act K a b c w p) := rfl

lemma reduced_tail {i : Fin 3} {w : List (Fin 3)} (h : Reduced (i :: w)) : Reduced w := by
  intro n hn
  have := h (n + 1) (by simp; omega)
  simpa using this

lemma reduced_cons {i : Fin 3} {w : List (Fin 3)} (h : Reduced w)
    (hi : ∀ j w', w = j :: w' → i ≠ j) : Reduced (i :: w) := by
  intro n hn
  rcases n with _ | n
  · cases w with
    | nil => simp at hn
    | cons j w' => simpa using hi j w' rfl
  · have := h n (by simp at hn; omega)
    simpa using this

/-- Hypotheses at one integer: (growth24) and positivity of the seed. -/
structure GrowthHyp (K a b c : ℤ) (s : Fin 3 → ℤ) : Prop where
  -- the seed `s` is positive and `K` dominates as in (growth24)
  pos : ∀ j, 1 ≤ s j
  big : 6 + |a| + |b| + |c| + 2 * (s 0 + s 1 + s 2) < K

lemma lin_abs_le (a b c : ℤ) (i : Fin 3) : |lin a b c i| ≤ |a| + |b| + |c| := by
  fin_cases i <;> simp [lin] <;> linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

lemma oth_ge_one (p : Fin 3 → ℤ) (hp : ∀ j, 1 ≤ p j) (i : Fin 3) : 1 ≤ oth p i := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  fin_cases i <;> simp [oth] <;> nlinarith

/-- Each coordinate other than `i` is at most `oth p i` (all coordinates positive). -/
lemma le_oth (p : Fin 3 → ℤ) (hp : ∀ j, 1 ≤ p j) (i j : Fin 3) (hij : j ≠ i) :
    p j ≤ oth p i := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  fin_cases i <;> fin_cases j <;> simp [oth] at hij ⊢ <;> nlinarith

/-- The effective growth factor `K - (|a| + |b| + |c|) - 2 (s0 + s1 + s2)`. -/
def Ks (K a b c : ℤ) (s : Fin 3 → ℤ) : ℤ := K - (|a| + |b| + |c|) - 2 * (s 0 + s 1 + s 2)

/-- The invariant along a reduced word: positive coordinates, the last changed coordinate is
the strict maximum, is at least `Ks * oth`, and at least `Ks ^ n`. -/
def Inv (k : ℤ) (w : List (Fin 3)) (p : Fin 3 → ℤ) : Prop :=
  (∀ j, 1 ≤ p j) ∧
  (∀ i w', w = i :: w' →
    (∀ j, j ≠ i → p j < p i) ∧ k * oth p i ≤ p i ∧ k ^ w.length ≤ p i)

/-- Forward growth (manuscript Lemma orbit25, the reverse direction). -/
theorem forward_growth (K a b c : ℤ) (s : Fin 3 → ℤ) (hG : GrowthHyp K a b c s) :
    ∀ w : List (Fin 3), Reduced w → Inv (Ks K a b c s) w (act K a b c w s) := by
  intro w
  induction w with
  | nil =>
    intro _
    refine ⟨hG.pos, ?_⟩
    intro i w' h
    simp at h
  | cons i w ih =>
    intro hred
    obtain ⟨hpos, hlast⟩ := ih (reduced_tail hred)
    set p := act K a b c w s with hp
    set k := Ks K a b c s with hk
    have hK := hG.big
    have hs0 := hG.pos 0; have hs1 := hG.pos 1; have hs2 := hG.pos 2
    have habc := lin_abs_le a b c i
    have hoth := oth_ge_one p hpos i
    have hk6 : 6 < k := by rw [hk, Ks]; linarith
    have hold : p i ≤ oth p i ∨ (w = [] ∧ p i ≤ s 0 + s 1 + s 2) := by
      cases w with
      | nil =>
        right
        refine ⟨rfl, ?_⟩
        have : p = s := rfl
        rw [this]
        fin_cases i <;> simp <;> linarith
      | cons j w' =>
        left
        have hij : i ≠ j := by
          have := hred 0 (by simp)
          simpa using this
        have hjmax := (hlast j w' rfl).1 i hij
        have hjle := le_oth p hpos i j (Ne.symm hij)
        linarith
    have hL3 : 0 ≤ |a| + |b| + |c| := by positivity
    have hl := neg_abs_le (lin a b c i)
    have hnew : k * oth p i ≤ K * oth p i + lin a b c i - p i := by
      have e1 : k * oth p i = K * oth p i - (|a| + |b| + |c|) * oth p i
          - 2 * (s 0 + s 1 + s 2) * oth p i := by rw [hk, Ks]; ring
      have m1 : |a| + |b| + |c| ≤ (|a| + |b| + |c|) * oth p i := by nlinarith
      rcases hold with h | ⟨_, h⟩
      · nlinarith
      · have m2 : s 0 + s 1 + s 2 ≤ (s 0 + s 1 + s 2) * oth p i := by nlinarith
        nlinarith
    have hR : vieta K a b c i p i = K * oth p i + lin a b c i - p i := vieta_self K a b c i p
    have h6o : 6 * oth p i ≤ k * oth p i := by nlinarith
    have hRbig : ∀ j, j ≠ i → p j < vieta K a b c i p i := by
      intro j hj
      have h1 := le_oth p hpos i j hj
      rw [hR]
      nlinarith
    have hRpos : 1 ≤ vieta K a b c i p i := by
      rw [hR]; nlinarith
    show Inv k (i :: w) (vieta K a b c i p)
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · rw [hj]; exact hRpos
      · rw [vieta_ne K a b c i j hj]; exact hpos j
    · intro i' w' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rw [vieta_ne K a b c i j hj]
        exact hRbig j hj
      · rw [oth_vieta, hR]; exact hnew
      · have hmax : k ^ w.length ≤ oth p i := by
          cases w with
          | nil => simpa using hoth
          | cons j w'' =>
            have hij : i ≠ j := by
              have := hred 0 (by simp)
              simpa using this
            have h1 := (hlast j w'' rfl).2.2
            have h2 := le_oth p hpos i j (Ne.symm hij)
            linarith
        simp only [List.length_cons, pow_succ]
        rw [hR]
        have hkn : (0 : ℤ) ≤ k ^ w.length := by positivity
        nlinarith

end SurfaceDigitLength
