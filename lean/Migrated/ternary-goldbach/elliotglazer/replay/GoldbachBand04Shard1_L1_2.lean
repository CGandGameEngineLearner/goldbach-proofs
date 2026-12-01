import GoldbachBand04Common
import GoldbachBand04Shard1_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_16 : Covered 32213033986 32217228290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_17 : Covered 32217228290 32221422594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_18 : Covered 32221422594 32225616898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_19 : Covered 32225616898 32229811202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_20 : Covered 32229811202 32234005506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_21 : Covered 32234005506 32238199810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_22 : Covered 32238199810 32242394114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_23 : Covered 32242394114 32246588418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
