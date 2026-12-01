import GoldbachBand03Common
import GoldbachBand03Shard3_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_80 : Covered 23891534850 23895729154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_81 : Covered 23895729154 23899923458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_82 : Covered 23899923458 23904117762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_83 : Covered 23904117762 23908312066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_84 : Covered 23908312066 23912506370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_85 : Covered 23912506370 23916700674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_86 : Covered 23916700674 23920894978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_87 : Covered 23920894978 23925089282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
