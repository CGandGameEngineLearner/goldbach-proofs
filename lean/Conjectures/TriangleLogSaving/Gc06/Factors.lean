import Conjectures.TriangleLogSaving.Gc06.Cuts
import Conjectures.TriangleLogSaving.Gc06.LF
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.DenseModel
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.CountingDensify

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- The cut-to-count argument adapts the verified GreenTao project,
-- Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.RelativeSzemeredi.
namespace TileC
noncomputable section
open GreenTao Finset

def factors {k N : ℕ} (R : Ridge k) (A : Finset (Fin k)) (f : Fin k → ZMod N → ℝ)
    (u : Fin k → (Fin k → ZMod N) → ℝ) (x : Fin k → ZMod N) :=
  ∏ j : Fin k, if j ∈ A then f j (lin R j x) else u j x

theorem masked {k N : ℕ} [NeZero N] {ν : Fin k → (Fin k → ZMod N) → ℝ}
    {δ η : ℝ} (h : HLinearForms k N ν δ) (hle : δ ≤ η) (A : Finset (Fin k)) :
    HLinearForms k N (fun j x => if j ∈ A then ν j x else 1) η := by
  refine ⟨fun j x => ?_, fun j => ?_, fun S hs => ?_⟩
  · dsimp only
    split
    · exact h.1 j x
    · exact zero_le_one
  · intro x y hxy
    simp only [h.2.1 j x y hxy]
  · have e := (h.2.2 (S.filter fun s => s.1 ∈ A)
      (fun s hmem => hs s (mem_filter.mp hmem).1)).trans hle
    simpa only [Finset.prod_filter] using e


end
end TileC
