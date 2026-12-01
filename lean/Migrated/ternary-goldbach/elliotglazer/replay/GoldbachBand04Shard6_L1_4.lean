import GoldbachBand04Common
import GoldbachBand04Shard6_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_32 : Covered 34964497410 34968691714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_33 : Covered 34968691714 34972886018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_34 : Covered 34972886018 34977080322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_35 : Covered 34977080322 34981274626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_36 : Covered 34981274626 34985468930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_37 : Covered 34985468930 34989663234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_38 : Covered 34989663234 34993857538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_39 : Covered 34993857538 34998051842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
