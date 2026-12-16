module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles003

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100010 : Box 0 73 288 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01000110 : Box 73 36 288 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01000111 : Box 109 37 288 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01001000 : Box 0 36 320 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01001001 : Box 36 37 320 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box010010100 : Box 0 36 352 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box010010101 : Box 0 36 368 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01001011 : Box 36 37 352 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
