import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

noncomputable section

open Filter
open scoped BigOperators
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.UpperAirClutchV1.BoxTowBank
open Conjectures.Bsd.UpperAirClutchV1.TourRace

theorem Conjectures.Bsd.UpperAsmCoreClutchV1 :
    Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreClutchProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    linarith
  · intro K fuel charge overhead hf hO
    let K' : ℝ := max 1 (max K (max fuel (max charge (max (1000 * overhead) 3200))))
    have h1 : 1 ≤ K' := le_max_left _ _
    have h2 : K ≤ K' := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : fuel ≤ K' := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h4 : charge ≤ K' := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h5 : 1000 * overhead ≤ K' := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h6 : 3200 ≤ K' := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    exact ⟨K', h1, h2, h3, h4, h5, h6⟩
  · intro I E _ _ L r S θ G R χ K K' scores hKK hblem hloss hbuy hpulse herr hnet hbank htour
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h1 := hnet i
      have h2 : K * loss (L.slot i) L.d ≤ K' * loss (L.slot i) L.d :=
        mul_le_mul_of_nonneg_right hKK (hloss i)
      linarith
    · intro i
      dsimp only
      have h1 := (hbank i).wins
      dsimp only at h1
      have hsum_nn : 0 ≤ blemish (L.slot i) + buy (L.slot i) * loss (L.slot i) L.d := by
        have hb := mul_nonneg (hbuy i) (hloss i)
        linarith [hblem i]
      have h2 : K * (blemish (L.slot i) + buy (L.slot i) * loss (L.slot i) L.d) ≤
          K' * (blemish (L.slot i) + buy (L.slot i) * loss (L.slot i) L.d) :=
        mul_le_mul_of_nonneg_right hKK hsum_nn
      linarith
    · intro j
      have h1 := (htour j).wins
      have hLB : 0 ≤ layoutBlemish L := by
        dsimp only [layoutBlemish]
        exact Finset.sum_nonneg fun i _ => hblem i
      have h1a : K * layoutBlemish L ≤ K' * layoutBlemish L :=
        mul_le_mul_of_nonneg_right hKK hLB
      have h1b : pulse L.d (some j) * (K * layoutBlemish L) ≤
          pulse L.d (some j) * (K' * layoutBlemish L) :=
        mul_le_mul_of_nonneg_left h1a (hpulse (some j))
      have h2a : K * layoutError L θ ≤ K' * layoutError L θ :=
        mul_le_mul_of_nonneg_right hKK herr
      have h2b : L.cover + K * layoutError L θ - L.reward R χ ≤
          L.cover + K' * layoutError L θ - L.reward R χ := by linarith
      have h2c : load L.d j ^ 2 * (L.cover + K * layoutError L θ - L.reward R χ) ≤
          load L.d j ^ 2 * (L.cover + K' * layoutError L θ - L.reward R χ) :=
        mul_le_mul_of_nonneg_left h2b (sq_nonneg _)
      linarith
