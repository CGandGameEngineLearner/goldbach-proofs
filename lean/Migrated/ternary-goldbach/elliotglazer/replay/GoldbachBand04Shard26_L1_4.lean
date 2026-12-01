import GoldbachBand04Common
import GoldbachBand04Shard26_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_32 : Covered 45701915650 45706109954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_33 : Covered 45706109954 45710304258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_34 : Covered 45710304258 45714498562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_35 : Covered 45714498562 45718692866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_36 : Covered 45718692866 45722887170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_37 : Covered 45722887170 45727081474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_38 : Covered 45727081474 45731275778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_39 : Covered 45731275778 45735470082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
