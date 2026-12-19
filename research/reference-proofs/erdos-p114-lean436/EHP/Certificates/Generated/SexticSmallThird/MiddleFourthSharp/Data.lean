module

public import EHP.Certificates.CriticalPairCover

@[expose] public section
namespace EHP.Certificates.SexticSmallThird.MiddleFourthSharp
open CriticalPair

set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 90000000

def caps : ℕ → ℚ
  | 1 => 575/1000
  | 2 => 786/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | _ => 0

abbrev Limit : ℚ := 1999/1000

abbrev BoxCovered (box : IntRectangle) := Covered 6 caps Limit box

end EHP.Certificates.SexticSmallThird.MiddleFourthSharp
