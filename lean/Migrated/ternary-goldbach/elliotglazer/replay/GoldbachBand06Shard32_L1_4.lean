import GoldbachBand06Common
import GoldbachBand06Shard32_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_32 : Covered 84893492226 84897686530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_33 : Covered 84897686530 84901880834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_34 : Covered 84901880834 84906075138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_35 : Covered 84906075138 84910269442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_36 : Covered 84910269442 84914463746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_37 : Covered 84914463746 84918658050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_38 : Covered 84918658050 84922852354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_39 : Covered 84922852354 84927046658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
