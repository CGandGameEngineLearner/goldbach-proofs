module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles017

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box100011100 : Box 73 36 608 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box100011101 : Box 73 36 624 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box100011110 : Box 109 37 608 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box100011111 : Box 109 37 624 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10010000 : Box 146 36 512 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10010001 : Box 182 37 512 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10010010 : Box 146 36 544 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10010011 : Box 182 37 544 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
