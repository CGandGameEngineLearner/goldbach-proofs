import GoldbachBand06Common
import GoldbachBand06Shard8_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_16 : Covered 71941481474 71945675778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_17 : Covered 71945675778 71949870082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_18 : Covered 71949870082 71954064386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_19 : Covered 71954064386 71958258690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_20 : Covered 71958258690 71962452994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_21 : Covered 71962452994 71966647298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_22 : Covered 71966647298 71970841602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_23 : Covered 71970841602 71975035906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
