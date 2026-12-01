import GoldbachBand04Common
import GoldbachBand04Shard19_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_0 : Covered 41809601538 41813795842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_1 : Covered 41813795842 41817990146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_2 : Covered 41817990146 41822184450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_3 : Covered 41822184450 41826378754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_4 : Covered 41826378754 41830573058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_5 : Covered 41830573058 41834767362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_6 : Covered 41834767362 41838961666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_7 : Covered 41838961666 41843155970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
