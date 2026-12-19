module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles011

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011100001 : Box 36 37 448 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011100010 : Box 0 36 464 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011100011 : Box 36 37 464 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01110010 : Box 0 36 480 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01110011 : Box 36 37 480 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011101000 : Box 73 36 448 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011101001 : Box 109 37 448 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011101010 : Box 73 36 464 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
