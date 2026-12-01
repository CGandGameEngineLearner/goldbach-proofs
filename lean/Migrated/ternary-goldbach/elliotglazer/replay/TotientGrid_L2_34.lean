import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_16
import TotientGrid_L1_3
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi713 : Nat.totient 713 = 660 := step (p := 23) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi717 : Nat.totient 717 = 476 := step (p := 3) (m := 239) (by decide +kernel) (by decide) phi239 (by decide +kernel)
theorem phi1438 : Nat.totient 1438 = 718 := step (p := 2) (m := 719) (by decide +kernel) (by decide) phi719 (by decide +kernel)
theorem phi721 : Nat.totient 721 = 612 := step (p := 7) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi723 : Nat.totient 723 = 480 := step (p := 3) (m := 241) (by decide +kernel) (by decide) phi241 (by decide +kernel)
theorem phi1454 : Nat.totient 1454 = 726 := step (p := 2) (m := 727) (by decide +kernel) (by decide) phi727 (by decide +kernel)
theorem phi731 : Nat.totient 731 = 672 := step (p := 17) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1466 : Nat.totient 1466 = 732 := step (p := 2) (m := 733) (by decide +kernel) (by decide) phi733 (by decide +kernel)
end GoldbachEnergy
