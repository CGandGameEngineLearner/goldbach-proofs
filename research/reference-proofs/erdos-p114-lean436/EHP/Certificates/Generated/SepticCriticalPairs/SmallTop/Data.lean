module

public import EHP.Certificates.CriticalPairCover

@[expose] public section
namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair

set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 90000000

def caps : ℕ → ℚ
  | 1 => 470/1000
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 7 caps Limit box

end EHP.Certificates.SepticCriticalPairs.SmallTop
