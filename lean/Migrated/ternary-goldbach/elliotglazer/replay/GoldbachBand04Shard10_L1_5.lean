import GoldbachBand04Common
import GoldbachBand04Shard10_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_40 : Covered 37145535490 37149729794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_41 : Covered 37149729794 37153924098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_42 : Covered 37153924098 37158118402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_43 : Covered 37158118402 37162312706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_44 : Covered 37162312706 37166507010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_45 : Covered 37166507010 37170701314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_46 : Covered 37170701314 37174895618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_47 : Covered 37174895618 37179089922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
