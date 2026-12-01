import GoldbachBand05Common
import GoldbachBand05Shard15_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_16 : Covered 54224741378 54228935682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_17 : Covered 54228935682 54233129986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_18 : Covered 54233129986 54237324290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_19 : Covered 54237324290 54241518594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_20 : Covered 54241518594 54245712898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_21 : Covered 54245712898 54249907202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_22 : Covered 54249907202 54254101506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_23 : Covered 54254101506 54258295810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
