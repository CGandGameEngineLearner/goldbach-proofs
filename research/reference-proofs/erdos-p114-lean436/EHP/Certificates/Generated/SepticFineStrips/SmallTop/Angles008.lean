module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles004

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01001100 : Box 73 36 320 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01001101 : Box 109 37 320 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01001110 : Box 73 36 352 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01001111 : Box 109 37 352 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01010000 : Box 146 36 256 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01010001 : Box 182 37 256 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box010100100 : Box 219 37 256 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box010100101 : Box 219 37 272 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
