import GoldbachBand05Common
import GoldbachBand05Shard23_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_24 : Covered 58553263106 58557457410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_25 : Covered 58557457410 58561651714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_26 : Covered 58561651714 58565846018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_27 : Covered 58565846018 58570040322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_28 : Covered 58570040322 58574234626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_29 : Covered 58574234626 58578428930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_30 : Covered 58578428930 58582623234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_31 : Covered 58582623234 58586817538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
