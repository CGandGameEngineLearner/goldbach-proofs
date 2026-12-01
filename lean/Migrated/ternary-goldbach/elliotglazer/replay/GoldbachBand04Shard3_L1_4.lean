import GoldbachBand04Common
import GoldbachBand04Shard3_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_32 : Covered 33353884674 33358078978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_33 : Covered 33358078978 33362273282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_34 : Covered 33362273282 33366467586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_35 : Covered 33366467586 33370661890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_36 : Covered 33370661890 33374856194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_37 : Covered 33374856194 33379050498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_38 : Covered 33379050498 33383244802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_39 : Covered 33383244802 33387439106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
