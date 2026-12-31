import Conjectures.TriangleLogSaving.Gu02.World

open Finset Filter
open scoped Classical
noncomputable section
namespace ShiftR

theorem fit (k h n m d e b : ℕ) (w : Stage k h n m d e b) (f : ℕ) (he : e = 8*f) :
    (n ≤ 2*k*(8*f*h) ∧ k*(8*f*h) ≤ 2*n) ∧
    (n ≤ 2*k*(3*(2*f*h)) ∧ k*(3*(2*f*h)) ≤ 2*n) ∧
    n ≤ k^2*(3*f) ∧ m*(3*f+3*f) = 8*f*h*(3*(2*f*h)) := by
  have hk := w.kH
  have hm := w.mE
  have hn := w.nH
  have hd : d ≤ 3*f := by
    have hl : 8*d ≤ 3*h*d := Nat.mul_le_mul_right d (by have := w.high; omega)
    rw [mul_assoc 3 h d,← w.eD,he] at hl
    omega
  have hn' : n = k*(8*f*h) := by rw [hn,hm,he,hk]; ring
  have hk' : n ≤ k^2*(3*f) := by rw [w.nd]; exact Nat.mul_le_mul_left _ hd
  refine ⟨by rw [mul_assoc 2 k,← hn']; omega, ?_,hk',?_⟩
  · rw [hn']
    constructor
    · calc
        _ = 8*(k*f*h) := by ring
        _ ≤ 12*(k*f*h) := by gcongr; decide
        _ = _ := by ring
    · calc
        _ = 6*(k*f*h) := by ring
        _ ≤ 16*(k*f*h) := by gcongr; decide
        _ = _ := by ring
  · rw [hm,he]
    ring

theorem fewBound (k h n m d e b : ℕ) (w : Stage k h n m d e b) (c x : ℕ)
    (h1 : c ≤ e*h) (h2 : h*x ≤ d*h^2 + 2*c) : x ≤ 3*e := by
  apply le_of_mul_le_mul_left _ w.hp
  calc
    _ ≤ _ := h2
    _ ≤ d*h^2 + 2*(e*h) := by gcongr
    _ = _ := by rw [w.eD]; ring
end ShiftR
