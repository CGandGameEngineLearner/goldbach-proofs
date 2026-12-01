import GoldbachBand06Common
import GoldbachBand06Shard31_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_8 : Covered 84255958018 84260152322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_9 : Covered 84260152322 84264346626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_10 : Covered 84264346626 84268540930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_11 : Covered 84268540930 84272735234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_12 : Covered 84272735234 84276929538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_13 : Covered 84276929538 84281123842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_14 : Covered 84281123842 84285318146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_15 : Covered 84285318146 84289512450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
