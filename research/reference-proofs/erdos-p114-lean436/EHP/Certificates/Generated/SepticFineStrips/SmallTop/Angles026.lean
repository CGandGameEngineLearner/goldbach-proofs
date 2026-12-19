module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Angles022

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10101111 : Box 256 37 672 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1011000 : Box 0 73 704 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1011001 : Box 73 73 704 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1011010 : Box 0 73 736 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1011011 : Box 73 73 736 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1011100 : Box 146 73 704 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1011101 : Box 219 74 704 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box1011110 : Box 146 73 736 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
