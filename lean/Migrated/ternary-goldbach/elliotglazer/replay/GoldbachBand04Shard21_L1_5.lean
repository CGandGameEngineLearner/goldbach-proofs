import GoldbachBand04Common
import GoldbachBand04Shard21_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_40 : Covered 43051115522 43055309826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_41 : Covered 43055309826 43059504130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_42 : Covered 43059504130 43063698434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_43 : Covered 43063698434 43067892738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_44 : Covered 43067892738 43072087042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_45 : Covered 43072087042 43076281346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_46 : Covered 43076281346 43080475650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_47 : Covered 43080475650 43084669954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
