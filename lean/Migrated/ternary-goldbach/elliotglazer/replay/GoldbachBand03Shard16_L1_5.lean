import GoldbachBand03Common
import GoldbachBand03Shard16_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_40 : Covered 30703084546 30707278850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_41 : Covered 30707278850 30711473154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_42 : Covered 30711473154 30715667458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_43 : Covered 30715667458 30719861762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_44 : Covered 30719861762 30724056066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_45 : Covered 30724056066 30728250370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_46 : Covered 30728250370 30732444674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_47 : Covered 30732444674 30736638978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
