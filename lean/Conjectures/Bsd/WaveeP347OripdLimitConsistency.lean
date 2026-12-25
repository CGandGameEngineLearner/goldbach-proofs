import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1
import Conjectures.Bsd.ClosureMegaBackApi

theorem Conjectures.Bsd.WaveeP347OripdLimitConsistency :
    (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {C : Conjectures.Bsd.SeedC03.Sheet} [C.Ab] [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.ProductLength] {s t : Finset ℕ} {F : ℕ → Conjectures.Bsd.TowerUnified.Pen T C} {G : Conjectures.Bsd.TowerUnified.Pen T C} (hs : ∀ i, (F i).supp = s) (ht : G.supp = t) (hd : Disjoint s t) (p q : Conjectures.Bsd.SeedC03.HMat ℕ → ℝ) (hp : ∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → Filter.Tendsto (fun i => ((F i).obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk) Filter.atTop (nhds (p W))) (hq : ∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On (s ∪ t) → Filter.Tendsto (fun i => (((F i).obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)) * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W))).rk) Filter.atTop (nhds (q W))), (∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → 0 ≤ p W) ∧ (∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On (s ∪ t) → 0 ≤ q W) ∧ (∀ W : Conjectures.Bsd.SeedC03.HMat ℕ, W.On s → W.On (s ∪ t) → q W = p W * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk)) := by
  intro T _ C _ _ _ _ _ _ _ s t F G _ _ _ p q hp hq
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    exact ge_of_tendsto' (hp W hW)
      (fun i => Conjectures.Bsd.SeedC03.Sheet.Ob.rk_nonneg _)
  · intro W hW
    exact ge_of_tendsto' (hq W hW)
      (fun i => Conjectures.Bsd.SeedC03.Sheet.Ob.rk_nonneg _)
  · intro W hsW hstW
    have hprod := (hp W hsW).mul_const ((G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk)
    have heq : (fun i => ((F i).obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)).rk) =
        (fun i => (((F i).obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W)) * (G.obj (Conjectures.Bsd.TowerUnified.HMatEquiv ℕ W))).rk) :=
      funext fun i =>
        (Conjectures.Bsd.SeedC03.Sheet.Ob.rk_mul _ _).symm
    rw [heq] at hprod
    exact tendsto_nhds_unique (hq W hstW) hprod
