import GoldbachBand02Common
import GoldbachBand02Shard8_L0_10
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_80 : Covered 20133438466 20137632770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_81 : Covered 20137632770 20141827074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_82 : Covered 20141827074 20146021378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_83 : Covered 20146021378 20150215682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_84 : Covered 20150215682 20154409986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_85 : Covered 20154409986 20158604290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_86 : Covered 20158604290 20162798594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_87 : Covered 20162798594 20166992898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
