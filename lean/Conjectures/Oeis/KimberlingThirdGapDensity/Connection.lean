import Mathlib
import Conjectures.Oeis.KimberlingThirdGapDensity.MoreCards
import Conjectures.Oeis.KimberlingThirdGapDensity.Cards
import Conjectures.Oeis.KimberlingThirdGapDensity.Head
import Conjectures.Oeis.KimberlingThirdGapDensity.BodyA
import Conjectures.Oeis.KimberlingThirdGapDensity.BodyB

namespace Kimberling.GapCertificate
open Deduced Patterns

def spatial (i : ℕ) : ℕ :=
  spatialPage0 i

def cards (i : ℕ) : ℕ :=
  if i < 60 then cardsPage0 i else
  cardsPage1 i

def offsets (i : ℕ) : ℕ :=
  offsetsPage0 i

def content (i : ℕ) : ℕ :=
  if i < 176 then contentPage0 i else
  if i < 288 then contentPage1 i else
  contentPage2 i

def premise : Table := fun i => (rule cards i).out (location spatial)
def records : Table := ledger offsets content

end Kimberling.GapCertificate
