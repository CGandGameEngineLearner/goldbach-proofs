module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles013

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011110100 : Box 146 36 480 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011110101 : Box 146 36 496 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011110110 : Box 182 37 480 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011110111 : Box 182 37 496 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011111000 : Box 219 37 448 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011111001 : Box 256 37 448 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0111110100 : Box 219 37 464 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0111110101 : Box 219 37 472 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
