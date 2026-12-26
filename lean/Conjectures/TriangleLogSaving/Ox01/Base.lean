import Conjectures.TriangleLogSaving.Ox04.Lower
namespace OX1
export OX4 (family Cuts State p17 p22 p23 p25 stocks ids smallCode tile dry stages forbidden allowed pool pick ids_eq pickPool pick_color dry_inj upper lower)
open Finset F
open scoped Classical
noncomputable section
def best := family.filter fun H => (quads (B ∪ H)).card = 4
def leftPair : Finset (Finset ℕ) := {{12,80,83},{12,86,90,119,132}}
def rightPair : Finset (Finset ℕ) := {{12,83,86,90},{12,80,119,132}}
end
end OX1
