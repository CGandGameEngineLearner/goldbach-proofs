import Mathlib
import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

/-!
Source problem: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/BSD/RADCOM/EC/Tower/Build/Levels.lean, 51–61 (Apache-2.0).
The proof below uses the exported core bridge and additive standardness
directly, without additional level laws.
-/
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedEcTower.Tower


theorem Conjectures.Bsd.ClosureP03CoreLevelMulStandard : (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.CoreBridge]
    (D : ℕ) (W V : Conjectures.Bsd.SeedEcTower.HMat ℕ) (a b : T.A),
    0 < D →
    (D ^ 2 • W).Standard True Conjectures.Bsd.SeedEcTower.color →
    (D ^ 2 • V).Standard True Conjectures.Bsd.SeedEcTower.color →
    a ∈ T.level D W →
    b ∈ T.level D V →
    a * b ∈ T.level D (W + V)) := by
  intro T _ D W V a b hD hW hV ha hb
  have hsum : (D ^ 2 • (W + V)).Standard True color := by
    rw [nsmul_add]
    refine ⟨HMat.Graded.add hW.integral hV.integral, ?_⟩
    intro i j hij
    change (2 : ℝ)⁻¹ • ((D ^ 2 • W) i j + (D ^ 2 • V) i j) ∈ Color.intCoeff True (color i)
    rw [smul_add]
    exact add_mem (hW.offdiag hij) (hV.offdiag hij)
  have hs := T.levelSection_mem D W a
  have ht := T.levelSection_mem D V b
  have he := T.ofSection_mul hD ⟨_, T.levelLine_strictWidth hW⟩
    ⟨_, T.levelLine_strictWidth hV⟩ hs ht
  rw [CoreBridge.ofSection_levelSection (T := T) ha,
    CoreBridge.ofSection_levelSection (T := T) hb,
    ← T.levelLine_add hW hV] at he
  rw [← he]
  exact CoreBridge.ofSection_level_mem (T := T) hD hsum _
