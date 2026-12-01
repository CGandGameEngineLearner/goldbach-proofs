import GoldbachBand05Common
import GoldbachBand05Shard12_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_0 : Covered 52547019778 52551214082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_1 : Covered 52551214082 52555408386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_2 : Covered 52555408386 52559602690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_3 : Covered 52559602690 52563796994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_4 : Covered 52563796994 52567991298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_5 : Covered 52567991298 52572185602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_6 : Covered 52572185602 52576379906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_7 : Covered 52576379906 52580574210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
