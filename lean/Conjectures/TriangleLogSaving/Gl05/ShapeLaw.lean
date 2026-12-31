import Conjectures.TriangleLogSaving.Gl05.Lag
import Conjectures.TriangleLogSaving.Gl05.Linear

-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PeakGL

open scoped Topology

open Crown
-- Adapted to the four paired columns from our GL06.

theorem shapeLaw {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t)
    (hcnt : 4*m ≤ (board v U t).card) :
    let Z := board v U t
    let n := spanN v
    let P := front n (S v) Z
    let Q := front n (-S v) Z
    ∀ E : Finset ℕ, E ⊆ free n P Q →
    (∀ x ∈ Z, 1 ≤ x - S v ∧ x + S v < n) →
    (∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E) →
    (∀ x ∈ mirror n E, x % 5 ≠ 0) →
    (∀ d : ℤ, (∀ x ∈ core v U t, x+d ∈ mirror n E) → d ∈ arms v) →
    ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ Icc 1 n, ∑ x ∈ E, lag P Q d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * mark Z v i ((n:ℤ)-x)) := by
  intro Z n P Q E sub hz hl he cover w hw
  have hc : 2 ≤ (core v U t).card := by
    have hu : (board v U t).card ≤ (core v U t).card + 1 := card_insert_le _ _
    have := h.large
    omega
  have hp := h.ds
  have hs := h.ss
  have hn : 1 ≤ n := by
    have := h.hh
    have := h.big
    unfold n spanN
    omega
  exact (legal (s:=S v) (by omega) hz hn w E sub).trans
    (linear h.divD hp hc h.ares h.cres he cover hl w hw)

theorem sideSizes {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t) :
    N ≤ spanN v ∧ spanN v ≤ 23*N ∧ 1024 ≤ spanN v ∧ Even (spanN v) := by
  have := h.big
  have hh := h.hh
  have hs := h.ss
  have hp := h.par
  unfold spanN
  rw [Nat.even_iff]
  omega

end PeakGL
