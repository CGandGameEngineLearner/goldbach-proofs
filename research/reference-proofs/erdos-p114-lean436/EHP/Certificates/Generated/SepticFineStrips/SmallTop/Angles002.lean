module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Data

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00011100 : Box 219 37 64 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00011101 : Box 256 37 64 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0001111 : Box 219 74 96 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0010000 : Box 0 73 128 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0010001 : Box 73 73 128 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00100100 : Box 0 36 160 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00100101 : Box 36 37 160 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0010011 : Box 73 73 160 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
