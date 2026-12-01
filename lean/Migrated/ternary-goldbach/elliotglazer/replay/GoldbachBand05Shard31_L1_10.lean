import GoldbachBand05Common
import GoldbachBand05Shard31_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_80 : Covered 63083111426 63087305730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_81 : Covered 63087305730 63091500034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_82 : Covered 63091500034 63095694338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_83 : Covered 63095694338 63099888642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_84 : Covered 63099888642 63104082946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_85 : Covered 63104082946 63108277250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_86 : Covered 63108277250 63112471554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_87 : Covered 63112471554 63116665858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
