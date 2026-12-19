module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles015

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10000001 : Box 36 37 512 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10000010 : Box 0 36 544 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10000011 : Box 36 37 544 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10000100 : Box 73 36 512 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10000101 : Box 109 37 512 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10000110 : Box 73 36 544 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10000111 : Box 109 37 544 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box10001000 : Box 0 73 576 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
