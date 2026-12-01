import GoldbachBand05Common
import GoldbachBand05Shard10_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_16 : Covered 51540386818 51544581122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_17 : Covered 51544581122 51548775426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_18 : Covered 51548775426 51552969730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_19 : Covered 51552969730 51557164034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_20 : Covered 51557164034 51561358338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_21 : Covered 51561358338 51565552642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_22 : Covered 51565552642 51569746946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_23 : Covered 51569746946 51573941250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
