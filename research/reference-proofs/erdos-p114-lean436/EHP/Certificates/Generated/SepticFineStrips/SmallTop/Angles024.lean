module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles020

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101001000 : Box 73 36 640 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101001001 : Box 73 36 656 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101001010 : Box 109 37 640 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101001011 : Box 109 37 656 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10100110 : Box 73 36 672 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10100111 : Box 109 37 672 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101010000 : Box 146 36 640 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box101010001 : Box 182 37 640 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
