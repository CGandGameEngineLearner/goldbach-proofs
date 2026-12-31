import Conjectures.TriangleLogSaving.Lc06.ShiftMark

namespace LC06.Shift
open Finset

variable (ltU : ∀ x ∈ U, x < k) (subQ : ∀ s b, Q s b ⊆ U)
  (unq : DiffClaim)

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_56970345 (s : Bool) (b : Bits) :
    C (Q s b) 56970345 = (if (4:Fin 5) ∈ b then 0 else 1) := by
  rw [double ltU subQ unq s b 56970345 (mem_Icc.mpr (by decide))
      152546723 209517068 2718331403 2775301748 (liftU rfl) (liftU rfl) rfl rfl (by decide) (by decide +kernel),
      h_152546723, h_209517068, h_2718331403, h_2775301748]
  by_cases hb : (4:Fin 5) ∈ b <;> simp [hb,bit]

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_920999721 (s : Bool) (b : Bits) :
    C (Q s b) 920999721 = (if (4:Fin 5) ∈ b then 0 else 1) := by
  rw [double ltU subQ unq s b 920999721 (mem_Icc.mpr (by decide))
      2718331403 152546723 2775301748 209517068 (liftU rfl) (liftU rfl) rfl rfl (by decide) (by decide +kernel),
      h_2718331403, h_152546723, h_2775301748, h_209517068]
  by_cases hb : (4:Fin 5) ∈ b <;> simp [hb,bit]

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_119316825 (s : Bool) (b : Bits) :
    C (Q s b) 119316825 = bit 0 b + bit 1 b := by
  rw [double ltU subQ unq s b 119316825 (mem_Icc.mpr (by decide))
      1946633234 2065950059 1325027088 1444343913 (liftU rfl) (liftU rfl) rfl rfl (by decide) (by decide +kernel),
      h_1946633234, h_2065950059, h_1325027088, h_1444343913]
  simp

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_621606146 (s : Bool) (b : Bits) :
    C (Q s b) 621606146 = 1 + bit 1 b * bit 0 b := by
  rw [double ltU subQ unq s b 621606146 (mem_Icc.mpr (by decide))
      1325027088 1946633234 1444343913 2065950059 (liftU rfl) (liftU rfl) rfl rfl (by decide) (by decide +kernel),
      h_1325027088, h_1946633234, h_1444343913, h_2065950059]

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_688293900 (s : Bool) (b : Bits) :
    C (Q s b) 688293900 = (if s then 1 else 0) * bit 0 b + bit 1 b * bit 2 b := by
  rw [double ltU subQ unq s b 688293900 (mem_Icc.mpr (by decide))
      1843118169 2531412069 2629972389 3318266289 (liftU rfl) (liftU rfl) rfl rfl (by decide) (by decide +kernel),
      h_1843118169, h_2531412069, h_2629972389, h_3318266289]

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_786854220 (s : Bool) (b : Bits) :
    C (Q s b) 786854220 = bit 0 b * bit 2 b + (if s then 1 else 0) * bit 1 b := by
  rw [double ltU subQ unq s b 786854220 (mem_Icc.mpr (by decide))
      2531412069 3318266289 1843118169 2629972389 (liftU rfl) (liftU rfl) rfl rfl (by decide) (by decide +kernel),
      h_2531412069, h_3318266289, h_1843118169, h_2629972389]

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_159126650 (s : Bool) (b : Bits) :
    C (Q s b) 159126650 = bit 2 b := by
  rw [single ltU subQ unq s b 159126650 (mem_Icc.mpr (by decide)) (by decide)
      1325027088 1484153738 (liftU rfl) (liftU rfl) rfl,
      h_1325027088, h_1484153738]
  simp

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_1076357665 (s : Bool) (b : Bits) :
    C (Q s b) 1076357665 = bit 3 b := by
  rw [single ltU subQ unq s b 1076357665 (mem_Icc.mpr (by decide)) (by decide)
      248669423 1325027088 (liftU rfl) (liftU rfl) rfl,
      h_248669423, h_1325027088]
  simp

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_565517316 (s : Bool) (b : Bits) :
    C (Q s b) 565517316 = bit 4 b := by
  rw [single ltU subQ unq s b 565517316 (mem_Icc.mpr (by decide)) (by decide)
      1325027088 1890544404 (liftU rfl) (liftU rfl) rfl,
      h_1325027088, h_1890544404]
  simp

set_option maxRecDepth 4000 in
include ltU subQ unq in
theorem read_1641874981 (s : Bool) (b : Bits) :
    C (Q s b) 1641874981 = bit 3 b * bit 4 b := by
  rw [single ltU subQ unq s b 1641874981 (mem_Icc.mpr (by decide)) (by decide)
      248669423 1890544404 (liftU rfl) (liftU rfl) rfl,
      h_248669423, h_1890544404]

end LC06.Shift
