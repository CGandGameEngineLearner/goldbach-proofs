import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

open Conjectures.Bsd.SeedEcTower

theorem Conjectures.Bsd.ClosureP03CoreZeroLevel : ∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.CoreBridge]
    [T.X.ProperConnected] (D : ℕ),
    0 < D →
    T.level D (0 : Conjectures.Bsd.SeedEcTower.HMat ℕ) =
      (1 : Submodule Conjectures.Bsd.SeedEcTower.KB T.A) := by

  intro T _ _ D hD
  have hstd : (D ^ 2 • (0 : HMat ℕ)).Standard True color := by
    rw [smul_zero]
    refine ⟨HMat.Graded.zero, ?_⟩
    intro i j hij
    simp
  have hOne : (1 : T.A) ∈ T.level D 0 := by
    have h := Tower.CoreBridge.ofSection_level_mem hD hstd (1 : T.X.Fn)
    rw [T.levelLine_zero D, T.ofSection_one hD] at h
    exact h
  apply le_antisymm
  · intro a ha
    let s := T.levelSection D 0 a
    have hs : s ∈ (0 : AG.Line T.X).sects := by
      have h := T.levelSection_mem D 0 a
      rw [T.levelLine_zero D] at h
      exact h
    have hreg : s ∈ T.X.Reg := AG.Line.mem_zero.mp hs
    let x0 : T.X (AG.LR.self KB) := fun i => (0 : ((color i).curve T.E).Proj (AG.LR.self KB))
    let k : KB := s x0
    have he : s = algebraMap KB T.X.Fn k := by
      apply AG.Space.Fn.ext
      intro R x
      let f : (AG.LR.self KB) →ₐ[KB] R := Algebra.ofId KB R
      let y := T.X.mapOne f x0
      have hxy := AG.Space.reg_const hreg x y
      have hm := (AG.Space.mem_Reg.mp hreg) (AG.Grid.one f) (fun _ => x0)
      calc
        s x = s y := hxy
        _ = f (s x0) := hm
        _ = (algebraMap KB T.X.Fn k) x := rfl
    have hA : T.ofSection D (T.levelLine D 0) s = a :=
      Tower.CoreBridge.ofSection_levelSection ha
    rw [T.levelLine_zero D, he, Algebra.algebraMap_eq_smul_one, map_smul, T.ofSection_one hD] at hA
    exact Submodule.mem_one.mpr ⟨k, (Algebra.algebraMap_eq_smul_one k).trans hA⟩
  · intro a ha
    obtain ⟨k, rfl⟩ := Submodule.mem_one.mp ha
    rw [Algebra.algebraMap_eq_smul_one]
    exact (T.level D 0).smul_mem k hOne
