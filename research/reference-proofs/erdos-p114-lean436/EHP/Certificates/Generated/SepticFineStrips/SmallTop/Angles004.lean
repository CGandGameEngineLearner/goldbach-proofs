module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles000

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00101101 : Box 36 37 224 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box00101110 : Box 73 36 224 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001011110 : Box 109 37 224 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box001011111 : Box 109 37 240 16 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0011000 : Box 146 73 128 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0011001 : Box 219 74 128 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0011010 : Box 146 73 160 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0011011 : Box 219 74 160 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
