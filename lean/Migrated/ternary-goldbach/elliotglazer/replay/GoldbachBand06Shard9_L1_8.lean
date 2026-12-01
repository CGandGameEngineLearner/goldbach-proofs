import GoldbachBand06Common
import GoldbachBand06Shard9_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_64 : Covered 72679678978 72683873282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_65 : Covered 72683873282 72688067586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_66 : Covered 72688067586 72692261890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_67 : Covered 72692261890 72696456194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_68 : Covered 72696456194 72700650498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_69 : Covered 72700650498 72704844802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_70 : Covered 72704844802 72709039106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_71 : Covered 72709039106 72713233410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
