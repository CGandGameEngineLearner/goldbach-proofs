import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

open Conjectures.Bsd.SeedEcTower

theorem Conjectures.Bsd.ClosureP03CoreLevelRealizeCanon : ∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.CoreBridge]
    (D : ℕ) (W : Conjectures.Bsd.SeedEcTower.HMat ℕ)
    (L : Conjectures.Bsd.SeedEcTower.AG.Line T.X) (s : T.X.Fn) (a : T.A),
    0 < D →
    (D ^ 2 • W).Standard True Conjectures.Bsd.SeedEcTower.color →
    T.Strict L →
    (T.levelLine D W - L).Ready 0 →
    s ∈ L.sects →
    T.ofSection D L s = a →
    a ∈ T.level D W ∧
      T.levelSection D W a = (T.levelLine D W - L).canon 0 * s := by

  intro T _ D W L s a hD hstd hL hready hs ha
  have hM : T.Strict (T.levelLine D W) := ⟨D ^ 2 • W, T.levelLine_strictWidth hstd⟩
  have hpic : L.pic = (T.levelLine D W).pic := (AG.Line.ready_sub.mp hready).2
  have ht : (T.levelLine D W - L).canon 0 * s ∈ (T.levelLine D W).sects :=
    AG.Line.mul_mem_sub hready.rigid.mem hs
  have eq : T.ofSection D (T.levelLine D W) ((T.levelLine D W - L).canon 0 * s) = a :=
    (T.ofSection_canon hD hL hM hpic hs).trans ha
  constructor
  · rw [← eq]
    exact Tower.CoreBridge.ofSection_level_mem hD hstd _
  · rw [← eq]
    exact Tower.CoreBridge.levelSection_ofSection hD hstd ht
