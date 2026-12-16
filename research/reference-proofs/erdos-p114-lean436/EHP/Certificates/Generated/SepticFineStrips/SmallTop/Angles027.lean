module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles023

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011111 : Box 219 74 736 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box11000000 : Box 0 36 768 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box11000001 : Box 36 37 768 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box11000010 : Box 0 36 800 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box11000011 : Box 36 37 800 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1100010 : Box 73 73 768 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box11000110 : Box 73 36 800 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box11000111 : Box 109 37 800 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
