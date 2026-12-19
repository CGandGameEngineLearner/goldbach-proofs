module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles010

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011011001 : Box 182 37 416 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011011010 : Box 146 36 432 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011011011 : Box 182 37 432 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011011100 : Box 219 37 416 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011011101 : Box 256 37 416 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011011110 : Box 219 37 432 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011011111 : Box 256 37 432 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011100000 : Box 0 36 448 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
