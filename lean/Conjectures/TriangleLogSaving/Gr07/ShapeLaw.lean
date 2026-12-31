import Conjectures.TriangleLogSaving.Gr07.Lag
import Conjectures.TriangleLogSaving.Gr07.Cancel
import Conjectures.TriangleLogSaving.Gr07.Scatter
import Conjectures.TriangleLogSaving.Gr07.Linear

-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

open Crown
-- Adapted to the central column from our GL06.

theorem shapeLaw {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t)
    (hc : 2 ≤ (core v U t).card) :
    let Z := board v U t
    let n := spanN v
    let X := wide v Z
    let P := front n (S v) X
    let Q := front n (-S v) X
    ∀ E : Finset ℕ, E ⊆ free n P Q →
    (∀ x ∈ X, 1 ≤ x - S v ∧ x + S v < n) →
    (∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E) →
    (∀ x ∈ mirror n E, x % 5 ≠ 0) →
    (∀ d : ℤ, (∀ x ∈ core v U t, x+d ∈ mirror n E) → d ∈ arms v) →
    ∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ Icc 1 n, ∑ x ∈ E, lag P Q d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * mark Z v i ((n:ℤ)-x)) := by
  intro Z n X P Q E sub hz hl he cover w hw
  have hn : 1 ≤ n := by
    have := h.hh
    have := h.big
    have := h.ss
    unfold n spanN
    omega
  have hsupp : ∃ C : Finset ℤ, ∀ z, liftW n E w z ≠ 0 → z ∈ C := by
    refine ⟨E.image (fun x : ℕ => (n:ℤ)-x), ?_⟩
    intro z hz'
    have hm : z ∈ mirror n E := by
      by_contra hf
      exact hz' (by simp [liftW,hf])
    obtain ⟨x,hx,eq⟩ := hm
    exact mem_image.mpr ⟨x,hx,eq.symm⟩
  exact (legal h.ss.1 hz hn w E sub).trans
    ((cancelWide Z v h.ds _ hsupp (scatter h.toDry).2.1).trans
      (linear h.divD h.kp h.ds hc h.ares h.cres he cover hl w hw))

theorem sideSizes {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t) :
    N ≤ spanN v ∧ spanN v ≤ 23*N ∧ 1024 ≤ spanN v ∧ Even (spanN v) := by
  have := h.big
  have hh := h.hh
  have hs := h.ss
  have hp := h.par
  unfold spanN
  rw [Nat.even_iff]
  omega

end OrbitH
