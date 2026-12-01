import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_31
import TotientGrid_L3_32
import TotientGrid_L4_29
import TotientGrid_L6_18
import TotientGrid_L8_10
import TotientGrid_L9_7
import TotientGrid_L9_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid400x404 : Covered 400 404 := pair grid400x402 grid402x404
theorem grid404x409 : Covered 404 409 := pair grid404x406 grid406x409
theorem grid415x418 : Covered 415 418 := pair cell415 grid416x418
theorem grid418x427 : Covered 418 427 := pair grid418x422 grid422x427
theorem grid432x434 : Covered 432 434 := pair cell432 cell433
theorem grid437x446 : Covered 437 446 := pair grid437x441 grid441x446
theorem grid448x450 : Covered 448 450 := pair cell448 cell449
theorem grid455x464 : Covered 455 464 := pair grid455x459 grid459x464
end GoldbachEnergy
