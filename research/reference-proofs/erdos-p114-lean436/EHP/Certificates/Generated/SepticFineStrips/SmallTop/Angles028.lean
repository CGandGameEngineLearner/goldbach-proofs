module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles024

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11001000 : Box 0 36 832 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box11001001 : Box 36 37 832 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1100101 : Box 0 73 864 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1100110 : Box 73 73 832 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1100111 : Box 73 73 864 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1101000 : Box 146 73 768 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1101001 : Box 146 73 800 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1101010 : Box 219 74 768 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
