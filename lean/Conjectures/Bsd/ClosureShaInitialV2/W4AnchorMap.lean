import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W1PlaceAndPnt

/-!
p619 W4+W5 Anchor Map — Direct `abbrev` / re-export bridge anchoring all 7
`ShaFiniteness` overlap modules onto merged `ClosureShaAvArenaV2` and
`ClosureShaAvImpossibleV1` (ZERO duplicate shadow structs, ZERO `p283` reuse,
ZERO `ClosureShaAvImpossibleV1.ShowTheory` dep!).

Anchored modules (all 7 W5 overlaps):
1. `OAI.NumberTheory.ShaFiniteness.Op.Space`   -> `ShaAvArenaV2.{SmallPort,Room,Spectator}`
2. `OAI.NumberTheory.ShaFiniteness.Op.VPlace`  -> `ShaAvArenaV2.VPlace`, `ShaAvImpossibleV1.{AllVPlace,VPlaceRep,VPlaceWeight}`
3. `OAI.NumberTheory.ShaFiniteness.FsMod.Menu`    -> `ShaAvImpossibleV1.{Stamp,Menu,targetMenu,CoreStamp,Opening}`
4. `OAI.NumberTheory.ShaFiniteness.FsMod.BAction` -> `ShaAvImpossibleV1.BAction`
5. `OAI.NumberTheory.ShaFiniteness.FsMod.Board`   -> `ShaAvImpossibleV1.Board`
6. `OAI.NumberTheory.ShaFiniteness.FsMod.Square`  -> `ShaAvImpossibleV1.{Cabinet,Square}`
7. `OAI.NumberTheory.ShaFiniteness.Base`       -> `ShaAvArenaV2.{Script,Gate}`, `ShaAvImpossibleV1.{WC,Stage,Tower}`

Note: `ClosureShaAvImpossibleV1.ShowTheory` is intentionally NOT imported or used.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W4

/-! ## 1. `ShaFiniteness.Op.Space` anchors (`ClosureShaAvArenaV2`) -/

abbrev SmallPort := Conjectures.Bsd.ShaAvArenaV2.SmallPort
abbrev Room := Conjectures.Bsd.ShaAvArenaV2.Room
abbrev Spectator := Conjectures.Bsd.ShaAvArenaV2.Spectator
abbrev Script := Conjectures.Bsd.ShaAvArenaV2.Script
abbrev Gate := Conjectures.Bsd.ShaAvArenaV2.Gate
abbrev Op := @Conjectures.Bsd.ShaAvArenaV2.Op
abbrev OpScalar := @Conjectures.Bsd.ShaAvImpossibleV1.OpScalar
abbrev Fits := Conjectures.Bsd.ShaAvArenaV2.Fits

/-! ## 2. `ShaFiniteness.Op.VPlace` anchors (`ArenaV2` + `ImpossibleV1`) -/

abbrev VPlace := Conjectures.Bsd.ShaAvArenaV2.VPlace
abbrev AllVPlace := Conjectures.Bsd.ShaAvImpossibleV1.AllVPlace
abbrev VPlaceRep := @Conjectures.Bsd.ShaAvImpossibleV1.VPlaceRep
abbrev VPlaceWeight := @Conjectures.Bsd.ShaAvImpossibleV1.VPlaceWeight

/-! ## 3. `ShaFiniteness.FsMod.{Menu, BAction, Board, Square}` anchors (`ImpossibleV1`) -/

abbrev Band := Conjectures.Bsd.ShaAvImpossibleV1.Band
abbrev Stamp := Conjectures.Bsd.ShaAvImpossibleV1.Stamp
abbrev Menu := Conjectures.Bsd.ShaAvImpossibleV1.Menu
abbrev targetMenu := Conjectures.Bsd.ShaAvImpossibleV1.targetMenu
abbrev CoreStamp := Conjectures.Bsd.ShaAvImpossibleV1.CoreStamp
abbrev Opening := Conjectures.Bsd.ShaAvImpossibleV1.Opening
abbrev BAction := Conjectures.Bsd.ShaAvImpossibleV1.BAction
abbrev Board := Conjectures.Bsd.ShaAvImpossibleV1.Board
abbrev Cabinet := Conjectures.Bsd.ShaAvImpossibleV1.Cabinet
abbrev FSSquare := Conjectures.Bsd.ShaAvImpossibleV1.Square
abbrev Tape := @Conjectures.Bsd.ShaAvImpossibleV1.Tape
abbrev TapeTheory := @Conjectures.Bsd.ShaAvImpossibleV1.TapeTheory
abbrev FoldedSq := Conjectures.Bsd.ShaAvImpossibleV1.FoldedSq
abbrev WC := @Conjectures.Bsd.ShaAvImpossibleV1.WC
abbrev Stage := Conjectures.Bsd.ShaAvImpossibleV1.Stage
abbrev Tower := @Conjectures.Bsd.ShaAvImpossibleV1.Tower
abbrev Fee := Conjectures.Bsd.ShaAvImpossibleV1.Fee

/-! ## 4. `ShaFiniteness.Base` anchors (pure Mathlib + `W1` re-exports) -/

abbrev W1Scale := Conjectures.Bsd.ShaInitialV2.W1.Scale
abbrev W1Hy := Conjectures.Bsd.ShaInitialV2.W1.Hy
abbrev W1Obj := Conjectures.Bsd.ShaInitialV2.W1.Obj
abbrev W1Arr := Conjectures.Bsd.ShaInitialV2.W1.Arr
abbrev W1ProdObj := Conjectures.Bsd.ShaInitialV2.W1.ProdObj
abbrev W1std := @Conjectures.Bsd.ShaInitialV2.W1.std
abbrev W1Grow := @Conjectures.Bsd.ShaInitialV2.W1.Grow
abbrev W1Much := @Conjectures.Bsd.ShaInitialV2.W1.Much

end Conjectures.Bsd.ShaInitialV2.W4
