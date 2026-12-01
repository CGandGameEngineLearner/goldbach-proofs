import GoldbachBand05Common
import GoldbachBand05Shard38_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_64 : Covered 66774098946 66778293250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_65 : Covered 66778293250 66782487554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_66 : Covered 66782487554 66786681858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_67 : Covered 66786681858 66790876162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_68 : Covered 66790876162 66795070466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_69 : Covered 66795070466 66799264770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_70 : Covered 66799264770 66803459074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_71 : Covered 66803459074 66807653378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
