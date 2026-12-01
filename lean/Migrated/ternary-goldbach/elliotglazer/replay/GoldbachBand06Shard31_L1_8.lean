import GoldbachBand06Common
import GoldbachBand06Shard31_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_64 : Covered 84490839042 84495033346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_65 : Covered 84495033346 84499227650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_66 : Covered 84499227650 84503421954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_67 : Covered 84503421954 84507616258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_68 : Covered 84507616258 84511810562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_69 : Covered 84511810562 84516004866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_70 : Covered 84516004866 84520199170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_71 : Covered 84520199170 84524393474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
