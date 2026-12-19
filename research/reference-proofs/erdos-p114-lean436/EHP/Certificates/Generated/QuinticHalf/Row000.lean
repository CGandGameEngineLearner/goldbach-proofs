module

public import EHP.Certificates.QuinticHalfData

@[expose] public section
namespace EHP.Certificates.QuinticHalf

set_option maxRecDepth 60000 in
def tree000 : Tree :=
(.leaf ⟨[],[],[],[]⟩)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem row000 : Covered 0 0 root :=
  ⟨tree000,by decide +kernel⟩

end EHP.Certificates.QuinticHalf
