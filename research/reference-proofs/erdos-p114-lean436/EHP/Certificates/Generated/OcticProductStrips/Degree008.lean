module

public import EHP.Certificates.Generated.OcticProductStrips.Row0
public import EHP.Certificates.Generated.OcticProductStrips.Row1
public import EHP.Certificates.Generated.OcticProductStrips.Row2
public import EHP.Certificates.Generated.OcticProductStrips.Row3
public import EHP.Certificates.Generated.OcticProductStrips.Row4
public import EHP.Certificates.Generated.OcticProductStrips.Row5
public import EHP.Certificates.Generated.OcticProductStrips.Row6
public import EHP.Certificates.Generated.OcticProductStrips.Row7
public import EHP.Certificates.Generated.OcticProductStrips.Row8
public import EHP.Certificates.Generated.OcticProductStrips.Row9
public import EHP.Certificates.Generated.OcticProductStrips.Row10
public import EHP.Certificates.Generated.OcticProductStrips.Row11
public import EHP.Certificates.Generated.OcticProductStrips.Row12
public import EHP.Certificates.Generated.OcticProductStrips.Row13
public import EHP.Certificates.Generated.OcticProductStrips.Row14
public import EHP.Certificates.Generated.OcticProductStrips.Row15
public import Mathlib.Tactic.IntervalCases

@[expose] public section
open Finset
namespace EHP.Certificates.OcticProductStrips

def height (x y : ℕ) : ℕ :=
  match x with
  | 0 => row0.getD y 0
  | 1 => row1.getD y 0
  | 2 => row2.getD y 0
  | 3 => row3.getD y 0
  | 4 => row4.getD y 0
  | 5 => row5.getD y 0
  | 6 => row6.getD y 0
  | 7 => row7.getD y 0
  | 8 => row8.getD y 0
  | 9 => row9.getD y 0
  | 10 => row10.getD y 0
  | 11 => row11.getD y 0
  | 12 => row12.getD y 0
  | 13 => row13.getD y 0
  | 14 => row14.getD y 0
  | 15 => row15.getD y 0
  | _ => 0

theorem height_checked (x y : ℕ) (hx : x < 16) (hy : y < 65) :
    OcticGridHeight x y (height x y) := by
  interval_cases x
  · exact checked0 ⟨y,hy⟩
  · exact checked1 ⟨y,hy⟩
  · exact checked2 ⟨y,hy⟩
  · exact checked3 ⟨y,hy⟩
  · exact checked4 ⟨y,hy⟩
  · exact checked5 ⟨y,hy⟩
  · exact checked6 ⟨y,hy⟩
  · exact checked7 ⟨y,hy⟩
  · exact checked8 ⟨y,hy⟩
  · exact checked9 ⟨y,hy⟩
  · exact checked10 ⟨y,hy⟩
  · exact checked11 ⟨y,hy⟩
  · exact checked12 ⟨y,hy⟩
  · exact checked13 ⟨y,hy⟩
  · exact checked14 ⟨y,hy⟩
  · exact checked15 ⟨y,hy⟩

def cellHeight (k i : ℕ) : ℕ := height (octicGridX i) (octicGridY k i)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
theorem area_checked : ∀ k : Fin 64, 16250 ≤ ∑ i ∈ range 256, cellHeight k i := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
