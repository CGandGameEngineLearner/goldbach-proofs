import Mathlib
import Conjectures.TriangleLogSaving.Da01.Count

open DASid Finset

theorem Conjectures.TriangleLogSaving.Da01 : (open scoped Classical in
∀ m d : ℕ, 3 ≤ m → 2 ≤ d →
let n := 4*2^m+1
let I := Finset.range n
let F := fun (u : ℕ → ℕ) (x : ℕ) (A : Finset (Fin d)) =>
 (m:ℤ) + (-1:ℤ)^A.card * (u x:ℤ)
∃ v w : ℕ → ℕ, (∑ x ∈ I, v x) = m^2 ∧ (∑ x ∈ I, w x) = m^2 ∧
 v 0 = m ∧ (∀ x ∈ I, x ≠ 0 → v x ≤ 1) ∧ (∀ x ∈ I, w x ≤ 2) ∧
 ∀ A : Finset (Fin d),
  (∑ x ∈ I, F v x A) = (∑ x ∈ I, F w x A) ∧
  (∀ x ∈ I, ∀ i : Fin d, i ∉ A →
   F v x A + F v x (insert i A) = F w x A + F w x (insert i A)) ∧
  ∀ B : Finset (Fin d), ∀ h ∈ I,
   (∑ x ∈ I, F v x A * F v ((x+h) % n) B) =
   (∑ x ∈ I, F w x A * F w ((x+h) % n) B)) := by
  classical
  intro m d _ _ n I F
  letI : NeZero n := ⟨by dsimp [n]; omega⟩
  let a : Fin m → ZMod n := fun i => ((2^i.val : ℕ) : ZMod n)
  let v := cnt (fun p => a p.1 - a p.2)
  let w := cnt (fun p => a p.1 + a p.2)
  have hv : ∑ x ∈ I, v x = m ^ 2 := total _
  have hw : ∑ x ∈ I, w x = m ^ 2 := total _
  obtain ⟨h0, h1, h2⟩ := bounds m
  refine ⟨v, w, hv, hw, h0, h1, h2, ?_⟩
  intro A
  have he : ∑ x ∈ I, (v x : ℤ) = ∑ x ∈ I, (w x : ℤ) := by
    exact_mod_cast hv.trans hw.symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [F, sum_add_distrib, ← mul_sum, he]
  · intro x _ i hi
    simp only [F, card_insert_of_notMem hi, pow_succ]
    ring
  · intro B h _
    have hshift : ∑ x ∈ I, (v ((x+h) % n) : ℤ) = ∑ x ∈ I, (w ((x+h) % n) : ℤ) := by
      have t : ∑ x ∈ I, v ((x+h) % n) = m ^ 2 := shifted _ h
      have u : ∑ x ∈ I, w ((x+h) % n) = m ^ 2 := shifted _ h
      exact_mod_cast t.trans u.symm
    have hcorr : ∑ x ∈ I, (v x : ℤ) * v ((x+h) % n) = ∑ x ∈ I, (w x : ℤ) * w ((x+h) % n) := by
      have e : ∑ x ∈ I, v x * v ((x+h) % n) = ∑ x ∈ I, w x * w ((x+h) % n) := corr a h
      exact_mod_cast e
    have eval (u : ℕ → ℕ) :
        (∑ x ∈ I, F u x A * F u ((x+h) % n) B) =
        (∑ _x ∈ I, (m : ℤ)*m) +
        (m * (-1:ℤ)^A.card) * (∑ x ∈ I, (u x : ℤ)) +
        (m * (-1:ℤ)^B.card) * (∑ x ∈ I, (u ((x+h) % n) : ℤ)) +
        ((-1:ℤ)^A.card * (-1:ℤ)^B.card) * (∑ x ∈ I, (u x : ℤ) * u ((x+h) % n)) := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      dsimp only [F]
      ring
    rw [eval v, eval w, he, hshift, hcorr]
