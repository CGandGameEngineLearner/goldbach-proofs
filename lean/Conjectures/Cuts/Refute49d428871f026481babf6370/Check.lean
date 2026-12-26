import Conjectures.Cuts.Refute49d428871f026481babf6370.Data
namespace RH

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 150000 in
theorem checked : ∀ t ∈ queries, ∀ s ∈ queries, t.1 < s.1 →
    ∀ p q : Bool, test t s p q ≠ 0 := by decide +kernel

end RH
