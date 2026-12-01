import GoldbachBand04Common
import GoldbachBand04Shard12_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_16 : Covered 38118614018 38122808322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_17 : Covered 38122808322 38127002626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_18 : Covered 38127002626 38131196930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_19 : Covered 38131196930 38135391234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_20 : Covered 38135391234 38139585538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_21 : Covered 38139585538 38143779842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_22 : Covered 38143779842 38147974146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_23 : Covered 38147974146 38152168450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
