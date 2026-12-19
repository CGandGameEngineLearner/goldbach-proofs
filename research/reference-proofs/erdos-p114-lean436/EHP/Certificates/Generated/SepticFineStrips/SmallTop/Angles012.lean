module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles008

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011000111 : Box 109 37 400 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011001000 : Box 0 36 416 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011001001 : Box 36 37 416 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011001010 : Box 0 36 432 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011001011 : Box 36 37 432 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011001100 : Box 73 36 416 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011001101 : Box 109 37 416 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011001110 : Box 73 36 432 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
