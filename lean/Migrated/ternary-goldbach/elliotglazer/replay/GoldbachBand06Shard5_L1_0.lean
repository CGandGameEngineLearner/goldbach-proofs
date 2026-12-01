import GoldbachBand06Common
import GoldbachBand06Shard5_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_0 : Covered 70263759874 70267954178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_1 : Covered 70267954178 70272148482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_2 : Covered 70272148482 70276342786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_3 : Covered 70276342786 70280537090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_4 : Covered 70280537090 70284731394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_5 : Covered 70284731394 70288925698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_6 : Covered 70288925698 70293120002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_7 : Covered 70293120002 70297314306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
