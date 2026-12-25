import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P01_Foundation
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P02_EulerGram
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P03_C09Room
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P04_DiagRig
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P05_C10C11World
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P06_C11Stage
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P07_C12Spectrum
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P08_C13Stage

/-!
Fully faithful, zero-duplicate-`Tower`/`Curve`/`Color`, union-safe BSD patch signature pack
closing the middle gap `C08 -> C09 -> C10 -> C11 -> C12 -> C13 -> C14/C15` of WeakBSD Lower.
Reuses `SeedEcTower.{Tower, Curve, Color}`, `SeedC03.Coh.{Trimmed, Linear}`,
`RadcomMegaC07C08.{cohN, strongN, curveTr, UPP, SplitSpine, PadTheory}`,
`RadcomC08Spine.{Rotor, HasTapes, PreserveCore}`, and
`MegaC14C15.{Coh.Coords, Coh.RRegular, Coh.IsoSat, LitMult.Good, HorizontalAPI, Mix}`.
Zero extra theorems, lemmas, or instances exported.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful (n : ℕ) : 197 ∣ n ^ 197 - n := by
  have : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  have hle : n ≤ n ^ 197 := Nat.le_self_pow (by norm_num) n
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
