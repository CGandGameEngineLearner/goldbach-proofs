module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles014

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0111110110 : Box 256 37 464 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0111110111 : Box 256 37 472 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011111100 : Box 219 37 480 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011111101 : Box 219 37 496 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0111111100 : Box 256 37 480 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0111111101 : Box 256 37 488 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011111111 : Box 256 37 496 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10000000 : Box 0 36 512 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
