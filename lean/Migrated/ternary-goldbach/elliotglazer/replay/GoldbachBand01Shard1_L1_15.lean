import GoldbachBand01Common
import GoldbachBand01Shard1_L0_15
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_120 : Covered 12248146946 12252341250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_121 : Covered 12252341250 12256535554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_122 : Covered 12256535554 12260729858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_123 : Covered 12260729858 12264924162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_124 : Covered 12264924162 12269118466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_125 : Covered 12269118466 12273312770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_126 : Covered 12273312770 12277507074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_127 : Covered 12277507074 12281701378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
