module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles012

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011101011 : Box 109 37 464 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01110110 : Box 73 36 480 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01110111 : Box 109 37 480 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011110000 : Box 146 36 448 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011110001 : Box 182 37 448 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011110010 : Box 146 36 464 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0111100110 : Box 182 18 464 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0111100111 : Box 200 19 464 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
