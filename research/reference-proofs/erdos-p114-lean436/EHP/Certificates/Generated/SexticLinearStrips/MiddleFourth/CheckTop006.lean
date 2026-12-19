module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem rowTop018_ok : grid.topCorrect 6 64 64 radix rowTop018 := by decide +kernel

theorem rowTop019_ok : grid.topCorrect 6 72 8 radix rowTop019 := by decide +kernel

theorem rowTop020_ok : grid.topCorrect 6 80 8 radix rowTop020 := by decide +kernel

end EHP.Certificates.SexticLinearStrips.MiddleFourth
