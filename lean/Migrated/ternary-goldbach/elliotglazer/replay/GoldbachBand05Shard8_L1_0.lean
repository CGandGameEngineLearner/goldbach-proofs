import GoldbachBand05Common
import GoldbachBand05Shard8_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_0 : Covered 50399536130 50403730434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_1 : Covered 50403730434 50407924738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_2 : Covered 50407924738 50412119042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_3 : Covered 50412119042 50416313346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_4 : Covered 50416313346 50420507650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_5 : Covered 50420507650 50424701954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_6 : Covered 50424701954 50428896258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_7 : Covered 50428896258 50433090562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
