import GoldbachBand06Common
import GoldbachBand06Shard42_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr42_8 : Covered 90161538050 90165732354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_9 : Covered 90165732354 90169926658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_10 : Covered 90169926658 90174120962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_11 : Covered 90174120962 90178315266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_12 : Covered 90178315266 90182509570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_13 : Covered 90182509570 90186703874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_14 : Covered 90186703874 90190898178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_15 : Covered 90190898178 90195092482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
