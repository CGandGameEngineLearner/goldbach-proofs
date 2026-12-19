module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles009

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011001111 : Box 109 37 432 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011010000 : Box 146 36 384 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011010001 : Box 146 36 400 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011010010 : Box 182 37 384 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011010011 : Box 182 37 400 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01101010 : Box 219 37 384 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01101011 : Box 256 37 384 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011011000 : Box 146 36 416 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
