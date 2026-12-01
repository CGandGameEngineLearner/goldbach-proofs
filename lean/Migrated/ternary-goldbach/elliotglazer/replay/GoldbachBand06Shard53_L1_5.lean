import GoldbachBand06Common
import GoldbachBand06Shard53_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr53_40 : Covered 96201335810 96205530114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_41 : Covered 96205530114 96209724418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_42 : Covered 96209724418 96213918722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_43 : Covered 96213918722 96218113026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_44 : Covered 96218113026 96222307330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_45 : Covered 96222307330 96226501634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_46 : Covered 96226501634 96230695938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_47 : Covered 96230695938 96234890242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
