module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles006

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01011010 : Box 146 36 352 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01011011 : Box 182 37 352 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01011100 : Box 219 37 320 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01011101 : Box 256 37 320 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01011110 : Box 219 37 352 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01011111 : Box 256 37 352 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0110000000 : Box 0 36 384 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0110000001 : Box 0 36 392 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
