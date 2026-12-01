module
public import LadderCheck
public import Pilot4096_L1_10
public import Pilot4096_L1_11
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a598 : Covers 99999869510281592837 99999872795722638337 := merge c1296 c1280 (by decide +kernel)
theorem a599 : Covers 99999866321142546437 99999869610610123777 := merge c1328 c1312 (by decide +kernel)
theorem a601 : Covers 99999863134436196357 99999866421471077377 := merge c1360 c1344 (by decide +kernel)
theorem a602 : Covers 99999859949407567877 99999863234764727297 := merge c1392 c1376 (by decide +kernel)
theorem a605 : Covers 99999856757668052997 99999860049736098817 := merge c1424 c1408 (by decide +kernel)
theorem a606 : Covers 99999853564628303877 99999856857996583937 := merge c1456 c1440 (by decide +kernel)
theorem a608 : Covers 99999850377712238597 99999853664956834817 := merge c1488 c1472 (by decide +kernel)
theorem a609 : Covers 99999847187734331397 99999850478040769537 := merge c1520 c1504 (by decide +kernel)
end Pilot4096
