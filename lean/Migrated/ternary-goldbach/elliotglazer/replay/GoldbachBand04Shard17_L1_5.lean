import GoldbachBand04Common
import GoldbachBand04Shard17_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_40 : Covered 40903631874 40907826178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_41 : Covered 40907826178 40912020482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_42 : Covered 40912020482 40916214786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_43 : Covered 40916214786 40920409090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_44 : Covered 40920409090 40924603394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_45 : Covered 40924603394 40928797698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_46 : Covered 40928797698 40932992002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_47 : Covered 40932992002 40937186306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
