module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles007

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box011000001 : Box 36 37 384 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011000010 : Box 0 36 400 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0110000110 : Box 36 37 400 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0110000111 : Box 36 37 408 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011000100 : Box 73 36 384 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0110001010 : Box 73 36 400 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0110001011 : Box 73 36 408 8 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box011000110 : Box 109 37 384 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
