module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles005

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010100110 : Box 256 37 256 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box010100111 : Box 256 37 272 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01010100 : Box 146 73 288 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01010101 : Box 146 73 304 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01010110 : Box 219 74 288 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01010111 : Box 219 74 304 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01011000 : Box 146 36 320 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01011001 : Box 182 37 320 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
