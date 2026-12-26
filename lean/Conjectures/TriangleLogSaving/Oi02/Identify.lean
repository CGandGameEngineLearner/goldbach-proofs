import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Plain

namespace Orchard.Seeds

def validSeed (b : Block) : Bool := !permitted b.1 || red b.1 || white b.1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem identified : (List.range 26).all (fun h => (blocks h).all validSeed) = true ∧
    marked.all permitted = true := by decide +kernel

theorem admitted {u : ℕ} (hu : red u) : permitted u :=
  List.all_eq_true.mp identified.2 u (List.contains_iff_mem.mp hu)

theorem marks {h : ℕ} (hp : h ∈ P) {b : Block} (hb : b ∈ blocks h)
    (ok : permitted b.1) (rows : ∀ i ∈ I, r i = cells (rowCode i)) :
    ¬ spanTest keep (cells b.1) ↔ red b.1 = true := by
  have chk : validSeed b = true := List.all_eq_true.mp
    (List.all_eq_true.mp identified.1 h (List.mem_range.mpr (Finset.mem_range.mp hp))) b hb
  simp only [validSeed,ok,Bool.not_true,Bool.false_or,Bool.or_eq_true] at chk
  exact ⟨fun ht => chk.resolve_right (fun e => ht (white_yes rows _ e)),red_no rows _⟩
end Orchard.Seeds
