module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles026

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1110011 : Box 73 73 928 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1110100 : Box 0 73 960 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1110101 : Box 0 73 992 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1110110 : Box 73 73 960 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1110111 : Box 73 73 992 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1111000 : Box 146 73 896 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1111001 : Box 146 73 928 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1111010 : Box 219 74 896 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
