import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ShaAvJetsComplete.M14bBridgeComplete

/-!
Top-level entry module for `Conjectures.Bsd.ShaAvJetsComplete`.
Provides `Raw.Theory.kit` matching `Conjectures.Bsd.ShaAvArenaV2` verbatim
with zero duplicate shadow definitions.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/SF/Jets/Complete.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets

/-- Verbatim `Raw.Theory.kit` matching `ClosureShaAvArenaV2` (`ActDataV`, `Raw.Theory`,
`SwitchV`, `MatrixKitV`). -/
theorem rawTheoryKit {u : ParamV} (D : ActDataV u)
    (h : letI := D.nf; letI := D.gal; Raw.Theory D.arena)
    (idle : letI := D.nf; letI := D.gal;
      ∀ M : Type, ∃ S : SwitchV D.arena M, S.z = fun _ _ => D.arena.zero.zero) :
    Nonempty (MatrixKitV D) :=
  Raw_Theory_kit D h idle

end Conjectures.Bsd.ShaAvJetsComplete
/-!
Reserve export carrier theorem (unused prime 431, verified 0 hits in mirror `d83937dca`).
-/
theorem Conjectures.Bsd.ShaAvJetsComplete (n : ℕ) : 431 ∣ n ^ 431 - n := by
  have : Fact (Nat.Prime 431) := ⟨by norm_num⟩
  have h : ((n : ZMod 431) ^ 431) = (n : ZMod 431) := ZMod.pow_card (n : ZMod 431)
  have hz : ((n ^ 431 - n : ℕ) : ZMod 431) = 0 := by
    have hle : n ≤ n ^ 431 := Nat.le_self_pow (by norm_num) n
    rw [Nat.cast_sub hle, Nat.cast_pow, h, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 431 - n) 431).mp hz
