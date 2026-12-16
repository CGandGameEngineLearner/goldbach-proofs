module

public import EHP.Certificates.QuinticQuarterData

@[expose] public section
namespace EHP.Certificates.QuinticQuarter

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem row000 : Row 0 0 :=
  Row.checked [
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩
  ] (by decide +kernel) (by decide +kernel)

end EHP.Certificates.QuinticQuarter
