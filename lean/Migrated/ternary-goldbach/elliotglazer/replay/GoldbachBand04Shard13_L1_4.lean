import GoldbachBand04Common
import GoldbachBand04Shard13_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_32 : Covered 38722593794 38726788098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_33 : Covered 38726788098 38730982402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_34 : Covered 38730982402 38735176706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_35 : Covered 38735176706 38739371010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_36 : Covered 38739371010 38743565314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_37 : Covered 38743565314 38747759618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_38 : Covered 38747759618 38751953922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_39 : Covered 38751953922 38756148226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
