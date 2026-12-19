module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles001

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001110000 : Box 146 36 192 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001110001 : Box 146 36 208 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00111001 : Box 182 37 192 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001110100 : Box 146 36 224 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001110101 : Box 182 37 224 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001110110 : Box 146 36 240 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001110111 : Box 182 37 240 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00111100 : Box 219 37 192 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
