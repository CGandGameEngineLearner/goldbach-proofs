import GoldbachBand04Common
import GoldbachBand04Shard25_L0_3
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_24 : Covered 45131490306 45135684610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_25 : Covered 45135684610 45139878914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_26 : Covered 45139878914 45144073218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_27 : Covered 45144073218 45148267522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_28 : Covered 45148267522 45152461826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_29 : Covered 45152461826 45156656130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_30 : Covered 45156656130 45160850434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_31 : Covered 45160850434 45165044738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
