import GoldbachBand03Common
import GoldbachBand03Shard3_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_40 : Covered 23723762690 23727956994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_41 : Covered 23727956994 23732151298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_42 : Covered 23732151298 23736345602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_43 : Covered 23736345602 23740539906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_44 : Covered 23740539906 23744734210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_45 : Covered 23744734210 23748928514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_46 : Covered 23748928514 23753122818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_47 : Covered 23753122818 23757317122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
