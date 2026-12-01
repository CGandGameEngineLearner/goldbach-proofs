import GoldbachBand04Common
import GoldbachBand04Shard9_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_16 : Covered 36508001282 36512195586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_17 : Covered 36512195586 36516389890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_18 : Covered 36516389890 36520584194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_19 : Covered 36520584194 36524778498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_20 : Covered 36524778498 36528972802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_21 : Covered 36528972802 36533167106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_22 : Covered 36533167106 36537361410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_23 : Covered 36537361410 36541555714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
