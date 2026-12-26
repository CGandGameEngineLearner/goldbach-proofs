import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Erase

namespace F.Cup.PB06
open Finset

def masterIx : Finset ℕ := {630,43,441,4690,4117,2672,849,1856,4226,3090,2297,4,2,8,9}

def trial (i j a : ℕ) := insert a ((masterIx.erase i).erase j)

end F.Cup.PB06
