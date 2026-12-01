import GoldbachBand06Common
import GoldbachBand06Shard8_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_8 : Covered 71907927042 71912121346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_9 : Covered 71912121346 71916315650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_10 : Covered 71916315650 71920509954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_11 : Covered 71920509954 71924704258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_12 : Covered 71924704258 71928898562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_13 : Covered 71928898562 71933092866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_14 : Covered 71933092866 71937287170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_15 : Covered 71937287170 71941481474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
