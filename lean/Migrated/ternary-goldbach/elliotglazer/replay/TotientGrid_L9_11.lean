import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_43
import TotientGrid_L4_44
import TotientGrid_L5_35
import TotientGrid_L6_27
import TotientGrid_L6_28
import TotientGrid_L6_29
import TotientGrid_L7_21
import TotientGrid_L8_15
import TotientGrid_L8_16
import TotientGrid_L8_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid599x601 : Covered 599 601 := pair cell599 cell600
theorem grid608x610 : Covered 608 610 := pair cell608 cell609
theorem grid610x614 : Covered 610 614 := pair grid610x612 grid612x614
theorem grid614x619 : Covered 614 619 := pair grid614x616 grid616x619
theorem grid623x625 : Covered 623 625 := pair cell623 cell624
theorem grid628x632 : Covered 628 632 := pair grid628x630 grid630x632
theorem grid632x637 : Covered 632 637 := pair grid632x634 grid634x637
theorem phi1280 : Nat.totient 1280 = 512 := step (p := 2) (m := 640) (by decide +kernel) (by decide) phi640 (by decide +kernel)
end GoldbachEnergy
