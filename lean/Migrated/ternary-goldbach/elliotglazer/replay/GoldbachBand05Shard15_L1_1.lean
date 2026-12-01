import GoldbachBand05Common
import GoldbachBand05Shard15_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_8 : Covered 54191186946 54195381250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_9 : Covered 54195381250 54199575554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_10 : Covered 54199575554 54203769858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_11 : Covered 54203769858 54207964162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_12 : Covered 54207964162 54212158466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_13 : Covered 54212158466 54216352770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_14 : Covered 54216352770 54220547074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_15 : Covered 54220547074 54224741378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
