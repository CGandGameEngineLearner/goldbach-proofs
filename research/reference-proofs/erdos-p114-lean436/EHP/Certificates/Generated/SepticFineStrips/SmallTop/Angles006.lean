module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles002

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00111101 : Box 256 37 192 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001111100 : Box 219 37 224 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001111101 : Box 219 37 240 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001111110 : Box 256 37 224 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001111111 : Box 256 37 240 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0100000 : Box 0 73 256 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01000010 : Box 73 36 256 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box01000011 : Box 109 37 256 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
