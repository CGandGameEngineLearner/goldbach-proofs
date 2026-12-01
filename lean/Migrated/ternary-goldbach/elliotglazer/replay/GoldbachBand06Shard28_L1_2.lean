import GoldbachBand06Common
import GoldbachBand06Shard28_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_16 : Covered 82678899714 82683094018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_17 : Covered 82683094018 82687288322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_18 : Covered 82687288322 82691482626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_19 : Covered 82691482626 82695676930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_20 : Covered 82695676930 82699871234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_21 : Covered 82699871234 82704065538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_22 : Covered 82704065538 82708259842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_23 : Covered 82708259842 82712454146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
