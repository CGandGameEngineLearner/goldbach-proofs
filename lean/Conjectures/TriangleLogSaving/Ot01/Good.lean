import Conjectures.TriangleLogSaving.Ot01.Parity
import Conjectures.TriangleLogSaving.Ot01.Balanced

namespace OT01
open Finset

theorem good {n : ℕ} (h : n ∈ budgets) : valid (H n) ∧ free (B ∪ H n) := by
  refine ⟨?_,Balanced.all_free h⟩
  intro C hc
  refine ⟨basicH h C hc,?_⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  exact Witness.legal (ix_subset h hk)

end OT01
