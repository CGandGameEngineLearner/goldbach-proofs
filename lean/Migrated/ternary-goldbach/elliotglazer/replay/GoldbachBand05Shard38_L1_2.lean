import GoldbachBand05Common
import GoldbachBand05Shard38_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_16 : Covered 66572772354 66576966658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_17 : Covered 66576966658 66581160962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_18 : Covered 66581160962 66585355266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_19 : Covered 66585355266 66589549570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_20 : Covered 66589549570 66593743874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_21 : Covered 66593743874 66597938178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_22 : Covered 66597938178 66602132482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_23 : Covered 66602132482 66606326786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
