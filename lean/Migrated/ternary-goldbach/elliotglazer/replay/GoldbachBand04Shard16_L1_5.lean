import GoldbachBand04Common
import GoldbachBand04Shard16_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_40 : Covered 40366760962 40370955266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_41 : Covered 40370955266 40375149570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_42 : Covered 40375149570 40379343874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_43 : Covered 40379343874 40383538178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_44 : Covered 40383538178 40387732482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_45 : Covered 40387732482 40391926786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_46 : Covered 40391926786 40396121090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_47 : Covered 40396121090 40400315394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
