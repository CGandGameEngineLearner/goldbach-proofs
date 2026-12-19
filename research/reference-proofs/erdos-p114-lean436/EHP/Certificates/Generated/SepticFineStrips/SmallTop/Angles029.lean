module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles025

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1101011 : Box 219 74 800 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1101100 : Box 146 73 832 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1101101 : Box 146 73 864 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1101110 : Box 219 74 832 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1101111 : Box 219 74 864 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1110000 : Box 0 73 896 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1110001 : Box 0 73 928 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1110010 : Box 73 73 896 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
