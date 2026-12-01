import GoldbachBand06Common
import GoldbachBand06Shard51_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr51_32 : Covered 95094039554 95098233858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_33 : Covered 95098233858 95102428162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_34 : Covered 95102428162 95106622466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_35 : Covered 95106622466 95110816770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_36 : Covered 95110816770 95115011074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_37 : Covered 95115011074 95119205378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_38 : Covered 95119205378 95123399682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr51_39 : Covered 95123399682 95127593986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r51_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
