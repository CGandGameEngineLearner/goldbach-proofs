module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles021

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101010010 : Box 146 36 656 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101010011 : Box 182 37 656 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10101010 : Box 146 36 672 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10101011 : Box 182 37 672 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101011000 : Box 219 37 640 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101011001 : Box 219 37 656 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10101101 : Box 256 37 640 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10101110 : Box 219 37 672 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
