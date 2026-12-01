import GoldbachBand03Common
import GoldbachBand03Shard1_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_24 : Covered 22582912002 22587106306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_25 : Covered 22587106306 22591300610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_26 : Covered 22591300610 22595494914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_27 : Covered 22595494914 22599689218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_28 : Covered 22599689218 22603883522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_29 : Covered 22603883522 22608077826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_30 : Covered 22608077826 22612272130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_31 : Covered 22612272130 22616466434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
