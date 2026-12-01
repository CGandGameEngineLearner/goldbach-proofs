import GoldbachBand05Common
import GoldbachBand05Shard16_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_8 : Covered 54728057858 54732252162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_9 : Covered 54732252162 54736446466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_10 : Covered 54736446466 54740640770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_11 : Covered 54740640770 54744835074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_12 : Covered 54744835074 54749029378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_13 : Covered 54749029378 54753223682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_14 : Covered 54753223682 54757417986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_15 : Covered 54757417986 54761612290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
