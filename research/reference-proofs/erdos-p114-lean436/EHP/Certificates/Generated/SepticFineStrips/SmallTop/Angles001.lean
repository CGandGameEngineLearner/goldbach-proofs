module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Data

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001000 : Box 146 73 0 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00010010 : Box 146 36 32 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00010011 : Box 182 37 32 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0001010 : Box 219 74 0 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00010110 : Box 219 37 32 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00010111 : Box 256 37 32 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0001100 : Box 146 73 64 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0001101 : Box 146 73 96 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
