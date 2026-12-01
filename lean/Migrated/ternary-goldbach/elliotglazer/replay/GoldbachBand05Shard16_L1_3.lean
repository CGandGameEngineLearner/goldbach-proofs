import GoldbachBand05Common
import GoldbachBand05Shard16_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_24 : Covered 54795166722 54799361026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_25 : Covered 54799361026 54803555330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_26 : Covered 54803555330 54807749634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_27 : Covered 54807749634 54811943938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_28 : Covered 54811943938 54816138242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_29 : Covered 54816138242 54820332546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_30 : Covered 54820332546 54824526850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_31 : Covered 54824526850 54828721154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
