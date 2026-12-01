import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_34
import TotientGrid_L4_36
import TotientGrid_L6_24
import TotientGrid_L8_12
import TotientGrid_L8_13
import TotientGrid_L9_4
import TotientGrid_L9_8
import TotientGrid_L9_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid464x473 : Covered 464 473 := pair grid464x468 grid468x473
theorem grid480x482 : Covered 480 482 := pair cell480 cell481
theorem grid486x491 : Covered 486 491 := pair grid486x488 grid488x491
theorem grid491x500 : Covered 491 500 := pair grid491x495 grid495x500
theorem grid502x505 : Covered 502 505 := pair cell502 grid503x505
theorem phi1024 : Nat.totient 1024 = 512 := step (p := 2) (m := 512) (by decide +kernel) (by decide) phi512 (by decide +kernel)
theorem grid519x528 : Covered 519 528 := pair grid519x523 grid523x528
theorem grid528x532 : Covered 528 532 := pair grid528x530 grid530x532
end GoldbachEnergy
