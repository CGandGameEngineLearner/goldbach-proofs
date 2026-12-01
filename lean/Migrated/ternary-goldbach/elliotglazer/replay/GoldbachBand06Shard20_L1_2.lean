import GoldbachBand06Common
import GoldbachBand06Shard20_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_16 : Covered 78383932418 78388126722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_17 : Covered 78388126722 78392321026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_18 : Covered 78392321026 78396515330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_19 : Covered 78396515330 78400709634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_20 : Covered 78400709634 78404903938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_21 : Covered 78404903938 78409098242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_22 : Covered 78409098242 78413292546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_23 : Covered 78413292546 78417486850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
