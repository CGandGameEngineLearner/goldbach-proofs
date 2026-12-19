module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Data

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00101000 : Box 0 36 192 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001010010 : Box 36 37 192 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001010011 : Box 36 37 208 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001010100 : Box 73 36 192 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001010101 : Box 73 36 208 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001010110 : Box 109 37 192 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001010111 : Box 109 37 208 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00101100 : Box 0 36 224 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
