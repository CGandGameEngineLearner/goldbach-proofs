import GoldbachBand06Common
import GoldbachBand06Shard31_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_0 : Covered 84222403586 84226597890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_1 : Covered 84226597890 84230792194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_2 : Covered 84230792194 84234986498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_3 : Covered 84234986498 84239180802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_4 : Covered 84239180802 84243375106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_5 : Covered 84243375106 84247569410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_6 : Covered 84247569410 84251763714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_7 : Covered 84251763714 84255958018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
