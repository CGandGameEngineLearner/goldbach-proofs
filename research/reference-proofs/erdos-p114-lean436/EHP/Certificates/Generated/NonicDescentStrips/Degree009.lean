module

public import EHP.Certificates.Generated.NonicDescentStrips.Row0
public import EHP.Certificates.Generated.NonicDescentStrips.Row1
public import EHP.Certificates.Generated.NonicDescentStrips.Row2
public import EHP.Certificates.Generated.NonicDescentStrips.Row3
public import EHP.Certificates.Generated.NonicDescentStrips.Row4
public import EHP.Certificates.Generated.NonicDescentStrips.Row5
public import EHP.Certificates.Generated.NonicDescentStrips.Row6
public import EHP.Certificates.Generated.NonicDescentStrips.Row7

@[expose] public section
open Finset
namespace EHP.Certificates.NonicDescentStrips

def height (x y : ℕ) : ℕ :=
  match x with
  | 0 => (row0.getD y 0)
  | 1 => (row1.getD y 0)
  | 2 => (row2.getD y 0)
  | 3 => (row3.getD y 0)
  | 4 => (row4.getD y 0)
  | 5 => (row5.getD y 0)
  | 6 => (row6.getD y 0)
  | 7 => (row7.getD y 0)
  | _ => 0

theorem height_checked (x y : ℕ) (hx : x < 8) (hy : y < 37) :
    NonicDescentHeight x y (height x y) := by
  interval_cases x
  · exact checked0 ⟨y,hy⟩
  · exact checked1 ⟨y,hy⟩
  · exact checked2 ⟨y,hy⟩
  · exact checked3 ⟨y,hy⟩
  · exact checked4 ⟨y,hy⟩
  · exact checked5 ⟨y,hy⟩
  · exact checked6 ⟨y,hy⟩
  · exact checked7 ⟨y,hy⟩

def cellHeight (k i : ℕ) : ℕ := height (stripGridX i) (stripGridY k i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem area_checked : ∀ k : Fin 36, 9661 ≤ ∑ i ∈ range 144, cellHeight k i := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
