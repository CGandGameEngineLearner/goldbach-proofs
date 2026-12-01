import GoldbachBand06Common
import GoldbachBand06Shard51_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr51_16 : Covered 95026930690 95031124994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_17 : Covered 95031124994 95035319298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_18 : Covered 95035319298 95039513602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_19 : Covered 95039513602 95043707906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_20 : Covered 95043707906 95047902210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_21 : Covered 95047902210 95052096514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_22 : Covered 95052096514 95056290818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_23 : Covered 95056290818 95060485122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
