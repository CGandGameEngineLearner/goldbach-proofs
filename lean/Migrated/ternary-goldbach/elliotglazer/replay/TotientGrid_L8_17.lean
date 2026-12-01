import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_47
import TotientGrid_L4_47
import TotientGrid_L4_48
import TotientGrid_L4_49
import TotientGrid_L6_31
import TotientGrid_L7_11
import TotientGrid_L7_22
import TotientGrid_L7_23
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid650x655 : Covered 650 655 := pair grid650x652 grid652x655
theorem grid655x657 : Covered 655 657 := pair cell655 cell656
theorem grid659x661 : Covered 659 661 := pair cell659 cell660
theorem grid664x668 : Covered 664 668 := pair grid664x666 grid666x668
theorem phi1344 : Nat.totient 1344 = 384 := step (p := 2) (m := 672) (by decide +kernel) (by decide) phi672 (by decide +kernel)
theorem grid675x677 : Covered 675 677 := pair cell675 cell676
theorem grid680x682 : Covered 680 682 := pair cell680 cell681
theorem grid684x686 : Covered 684 686 := pair cell684 cell685
end GoldbachEnergy
