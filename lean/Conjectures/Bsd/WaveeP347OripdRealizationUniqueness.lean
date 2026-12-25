import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1
import Conjectures.Bsd.ClosureMegaBackApi

theorem Conjectures.Bsd.WaveeP347OripdRealizationUniqueness :
    (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {C : Conjectures.Bsd.SeedC03.Sheet} [C.Ab] [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.ProductLength] {s t : Finset ℕ} {G A A' : Conjectures.Bsd.TowerUnified.Pen T C} (p q : Conjectures.Bsd.SeedC03.HMat ℕ → ℝ) (hA : ∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → (A.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk = p W) (hA' : ∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → (A'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk = p W) (hAG : ∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On (s ∪ t) → ((A.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)) * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W))).rk = q W) (hA'G : ∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On (s ∪ t) → ((A'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)) * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W))).rk = q W), (∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → (A.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk = (A'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk ∧ 0 ≤ p W) ∧ (∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On (s ∪ t) → ((A.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)) * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W))).rk = ((A'.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)) * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W))).rk ∧ 0 ≤ q W) ∧ (∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → W.On (s ∪ t) → q W = p W * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk)) := by
  intro T _ C _ _ _ _ _ _ _ s t G A A' p q hA hA' hAG hA'G
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    refine ⟨(hA W hW).trans (hA' W hW).symm, ?_⟩
    rw [← hA W hW]
    exact Conjectures.Bsd.SeedC03.Sheet.Ob.rk_nonneg _
  · intro W hW
    refine ⟨(hAG W hW).trans (hA'G W hW).symm, ?_⟩
    rw [← hAG W hW]
    exact Conjectures.Bsd.SeedC03.Sheet.Ob.rk_nonneg _
  · intro W hsW hstW
    rw [← hAG W hstW, Conjectures.Bsd.SeedC03.Sheet.Ob.rk_mul, hA W hsW]
