import GoldbachBand01Common
import GoldbachBand01Shard7_L0_2
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_16 : Covered 15033164802 15037359106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_17 : Covered 15037359106 15041553410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_18 : Covered 15041553410 15045747714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_19 : Covered 15045747714 15049942018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_20 : Covered 15049942018 15054136322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_21 : Covered 15054136322 15058330626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_22 : Covered 15058330626 15062524930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_23 : Covered 15062524930 15066719234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
