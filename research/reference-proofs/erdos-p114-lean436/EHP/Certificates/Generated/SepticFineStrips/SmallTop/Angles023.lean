module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles019

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10011110 : Box 219 37 608 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10011111 : Box 256 37 608 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101000000 : Box 0 36 640 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101000001 : Box 0 36 656 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101000010 : Box 36 37 640 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101000011 : Box 36 37 656 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10100010 : Box 0 36 672 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10100011 : Box 36 37 672 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
