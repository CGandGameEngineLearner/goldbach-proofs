module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles027

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1111011 : Box 219 74 928 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1111100 : Box 146 73 960 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1111101 : Box 146 73 992 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1111110 : Box 219 74 960 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1111111 : Box 219 74 992 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
