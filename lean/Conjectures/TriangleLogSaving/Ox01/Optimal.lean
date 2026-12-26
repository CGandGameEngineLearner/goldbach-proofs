import Conjectures.TriangleLogSaving.Ox01.Base
import Conjectures.TriangleLogSaving.Ox01.Reject
import Conjectures.TriangleLogSaving.Ox01.Safe
namespace OX1
open F Finset
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma optimal {k q} (hk : k ∈ stages) (hq : q ∈ stocks) :
    (couple k ∪ dry q) ∈ best ↔ allowed k q := by
  constructor
  · exact Loss.necess hk
  intro hs
  have h := (lower hk hq).1
  obtain ⟨ht,hf⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨h,le_antisymm (Safety.suffice hq hs) (unavoidable _ ht hf)⟩
end OX1
