import GoldbachBand06Common
import GoldbachBand06Shard26_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_64 : Covered 81806484482 81810678786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_65 : Covered 81810678786 81814873090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_66 : Covered 81814873090 81819067394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_67 : Covered 81819067394 81823261698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_68 : Covered 81823261698 81827456002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_69 : Covered 81827456002 81831650306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_70 : Covered 81831650306 81835844610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_71 : Covered 81835844610 81840038914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
