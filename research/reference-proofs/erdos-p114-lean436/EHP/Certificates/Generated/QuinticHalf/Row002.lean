module

public import EHP.Certificates.QuinticHalfData

@[expose] public section
namespace EHP.Certificates.QuinticHalf

set_option maxRecDepth 60000 in
def tree002 : Tree :=
(.leaf ⟨[],[],[],[]⟩)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem row002 : Covered 2 0 root :=
  ⟨tree002,by decide +kernel⟩

end EHP.Certificates.QuinticHalf
