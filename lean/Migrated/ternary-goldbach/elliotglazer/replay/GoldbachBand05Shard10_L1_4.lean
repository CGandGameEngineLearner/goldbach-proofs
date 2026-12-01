import GoldbachBand05Common
import GoldbachBand05Shard10_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_32 : Covered 51607495682 51611689986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_33 : Covered 51611689986 51615884290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_34 : Covered 51615884290 51620078594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_35 : Covered 51620078594 51624272898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_36 : Covered 51624272898 51628467202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_37 : Covered 51628467202 51632661506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_38 : Covered 51632661506 51636855810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_39 : Covered 51636855810 51641050114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
