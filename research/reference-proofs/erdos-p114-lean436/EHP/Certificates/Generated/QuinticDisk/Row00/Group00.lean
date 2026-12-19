module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d00b0000 : Covered 0 0 ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩ :=
  ⟨(.packed 0 0 0 0), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
