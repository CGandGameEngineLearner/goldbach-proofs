module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles016

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box100010010 : Box 0 36 592 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box100010011 : Box 36 37 592 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10001010 : Box 73 36 576 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10001011 : Box 109 37 576 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box100011000 : Box 0 36 608 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box100011001 : Box 36 37 608 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box100011010 : Box 0 36 624 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box100011011 : Box 36 37 624 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
