import GoldbachBand06Common
import GoldbachBand06Shard16_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_8 : Covered 76202894338 76207088642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_9 : Covered 76207088642 76211282946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_10 : Covered 76211282946 76215477250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_11 : Covered 76215477250 76219671554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_12 : Covered 76219671554 76223865858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_13 : Covered 76223865858 76228060162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_14 : Covered 76228060162 76232254466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_15 : Covered 76232254466 76236448770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
