module

public import EHP.Certificates.Generated.SepticFineStrips.SmallTop.Data

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.SmallTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0000000 : Box 0 73 0 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0000001 : Box 0 73 32 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0000010 : Box 73 73 0 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0000011 : Box 73 73 32 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0000100 : Box 0 73 64 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0000101 : Box 0 73 96 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0000110 : Box 73 73 64 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

theorem box0000111 : Box 73 73 96 32 :=
  .terminal _ (by rw [← Grid.massSum_eq]; decide +kernel)

end EHP.Certificates.SepticFineStrips.SmallTop
