module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles018

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10010100 : Box 219 37 512 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10010101 : Box 256 37 512 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1001011 : Box 219 74 544 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10011000 : Box 146 36 576 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10011001 : Box 182 37 576 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10011010 : Box 146 36 608 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10011011 : Box 182 37 608 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1001110 : Box 219 74 576 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
