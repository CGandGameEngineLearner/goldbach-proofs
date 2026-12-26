import Mathlib
import Conjectures.TriangleLogSaving.Os04.Pass0
import Conjectures.TriangleLogSaving.Os04.Pass1
import Conjectures.TriangleLogSaving.Os04.Pass2
import Conjectures.TriangleLogSaving.Os04.Pass3
import Conjectures.TriangleLogSaving.Os04.Pass4
import Conjectures.TriangleLogSaving.Os04.Pass5
import Conjectures.TriangleLogSaving.Os04.Pass6
import Conjectures.TriangleLogSaving.Os04.Pass7
import Conjectures.TriangleLogSaving.Os04.Raised

namespace F.Request
open Finset

set_option maxRecDepth 65536 in
theorem marked {i j : ℕ} (hi : i < needSize) (hj : j < 4777)
    (h : check (extra j) (bad (wanted i)) = true) : (gMask j).testBit i = true := by
  have cases' : ∀ k < 8, segment k = true := by
    intro k hk
    interval_cases k
    · exact pass0
    · exact pass1
    · exact pass2
    · exact pass3
    · exact pass4
    · exact pass5
    · exact pass6
    · exact pass7
  have u := List.all_eq_true.mp (cases' (j/600) (by omega)) (j % 600) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at u
  have w := List.all_eq_true.mp u i (List.mem_range.mpr hi)
  simpa only [h,Bool.not_true,Bool.false_or] using w

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem coverage {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ} (hs : sep (B ∪ H))
    (ha : Encodes H a) : ∀ i < needSize, ∃ j ∈ H.image a, (gMask j).testBit i = true := by
  intro i hi
  have q := requested hi
  obtain ⟨C,hC,hh⟩ := scarce hs q
  have f := ha.2 C hC
  exact ⟨a C,mem_image_of_mem a hC,marked hi f.1 (flagged f q hh)⟩
end F.Request
