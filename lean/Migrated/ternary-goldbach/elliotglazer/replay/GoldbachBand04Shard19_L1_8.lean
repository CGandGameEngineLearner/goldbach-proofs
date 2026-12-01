import GoldbachBand04Common
import GoldbachBand04Shard19_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_64 : Covered 42078036994 42082231298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_65 : Covered 42082231298 42086425602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_66 : Covered 42086425602 42090619906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_67 : Covered 42090619906 42094814210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_68 : Covered 42094814210 42099008514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_69 : Covered 42099008514 42103202818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_70 : Covered 42103202818 42107397122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_71 : Covered 42107397122 42111591426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
