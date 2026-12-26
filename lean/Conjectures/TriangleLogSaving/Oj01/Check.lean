import Conjectures.TriangleLogSaving.Oj01.Scan

/- Keeping the proof checks separate bounds the memory needed to replay them. -/
namespace OJOne

set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested0 : groupCheck 0 50 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested50 : groupCheck 50 20 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested70 : groupCheck 70 16 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested86 : groupCheck 86 13 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested99 : groupCheck 99 11 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested110 : groupCheck 110 10 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested120 : groupCheck 120 10 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested130 : groupCheck 130 9 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested139 : groupCheck 139 8 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested147 : groupCheck 147 8 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested155 : groupCheck 155 7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested162 : groupCheck 162 7 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 160000000 in
theorem tested169 : groupCheck 169 2 = true := by decide +kernel

theorem passedGroup {s n x : ℕ} (h : groupCheck s n = true)
    (h₁ : s ≤ x) (h₂ : x < s+n) : pointCheck x = true := by
  exact List.all_eq_true.mp h x (List.mem_range'.mpr ⟨x-s, by omega, by omega⟩)

theorem everyPoint (x : ℕ) (hx : x ∈ D) : pointCheck x = true := by
  have hx' : x < 171 := Finset.mem_range.mp hx
  by_cases h50 : x < 50
  · exact passedGroup tested0 (by omega) (by omega)
  by_cases h70 : x < 70
  · exact passedGroup tested50 (by omega) (by omega)
  by_cases h86 : x < 86
  · exact passedGroup tested70 (by omega) (by omega)
  by_cases h99 : x < 99
  · exact passedGroup tested86 (by omega) (by omega)
  by_cases h110 : x < 110
  · exact passedGroup tested99 (by omega) (by omega)
  by_cases h120 : x < 120
  · exact passedGroup tested110 (by omega) (by omega)
  by_cases h130 : x < 130
  · exact passedGroup tested120 (by omega) (by omega)
  by_cases h139 : x < 139
  · exact passedGroup tested130 (by omega) (by omega)
  by_cases h147 : x < 147
  · exact passedGroup tested139 (by omega) (by omega)
  by_cases h155 : x < 155
  · exact passedGroup tested147 (by omega) (by omega)
  by_cases h162 : x < 162
  · exact passedGroup tested155 (by omega) (by omega)
  by_cases h169 : x < 169
  · exact passedGroup tested162 (by omega) (by omega)
  exact passedGroup tested169 (by omega) (by omega)

end OJOne
