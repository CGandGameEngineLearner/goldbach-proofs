import GoldbachBand05Common
import GoldbachBand05Shard3_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_16 : Covered 47782290434 47786484738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_17 : Covered 47786484738 47790679042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_18 : Covered 47790679042 47794873346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_19 : Covered 47794873346 47799067650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_20 : Covered 47799067650 47803261954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_21 : Covered 47803261954 47807456258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_22 : Covered 47807456258 47811650562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_23 : Covered 47811650562 47815844866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
