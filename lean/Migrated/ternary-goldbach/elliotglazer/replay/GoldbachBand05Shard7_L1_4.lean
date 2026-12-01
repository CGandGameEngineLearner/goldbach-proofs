import GoldbachBand05Common
import GoldbachBand05Shard7_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_32 : Covered 49996882946 50001077250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_33 : Covered 50001077250 50005271554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_34 : Covered 50005271554 50009465858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_35 : Covered 50009465858 50013660162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_36 : Covered 50013660162 50017854466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_37 : Covered 50017854466 50022048770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_38 : Covered 50022048770 50026243074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_39 : Covered 50026243074 50030437378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
