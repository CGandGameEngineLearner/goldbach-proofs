import GoldbachBand03Common
import GoldbachBand03Shard3_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_32 : Covered 23690208258 23694402562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_33 : Covered 23694402562 23698596866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_34 : Covered 23698596866 23702791170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_35 : Covered 23702791170 23706985474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_36 : Covered 23706985474 23711179778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_37 : Covered 23711179778 23715374082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_38 : Covered 23715374082 23719568386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_39 : Covered 23719568386 23723762690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
