import GoldbachBand06Common
import GoldbachBand06Shard8_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_32 : Covered 72008590338 72012784642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_33 : Covered 72012784642 72016978946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_34 : Covered 72016978946 72021173250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_35 : Covered 72021173250 72025367554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_36 : Covered 72025367554 72029561858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_37 : Covered 72029561858 72033756162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_38 : Covered 72033756162 72037950466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_39 : Covered 72037950466 72042144770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
