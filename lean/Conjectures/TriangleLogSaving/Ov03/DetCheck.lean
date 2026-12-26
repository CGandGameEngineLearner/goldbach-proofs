import Conjectures.TriangleLogSaving.Ov03.Values
import Conjectures.TriangleLogSaving.Ov03.Tables

namespace OV03

def clears (b : ℕ) : Prop := ∀ t ∈ rest, det b t.1 t.2.1 t.2.2 ≠ 0
instance (b : ℕ) : Decidable (clears b) := by unfold clears; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem initial : clears 0 := by decide +kernel
end OV03
