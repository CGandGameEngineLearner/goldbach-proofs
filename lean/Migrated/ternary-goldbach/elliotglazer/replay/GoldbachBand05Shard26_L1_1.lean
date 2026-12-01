import GoldbachBand05Common
import GoldbachBand05Shard26_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_8 : Covered 60096766978 60100961282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_9 : Covered 60100961282 60105155586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_10 : Covered 60105155586 60109349890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_11 : Covered 60109349890 60113544194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_12 : Covered 60113544194 60117738498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_13 : Covered 60117738498 60121932802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_14 : Covered 60121932802 60126127106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_15 : Covered 60126127106 60130321410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
