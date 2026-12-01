import WideSource22
import PilotPrimeProductBasis
import WideProbe22Interval_L1_0
namespace SmallGoldbach.WideProbe22
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem covered : Covered 268503344130 269040215042 := (SmallGoldbach.join (SmallGoldbach.join (SmallGoldbach.join c0 c8) (SmallGoldbach.join c16 c24)) (SmallGoldbach.join (SmallGoldbach.join c32 c40) (SmallGoldbach.join c48 c56)))
end SmallGoldbach.WideProbe22
