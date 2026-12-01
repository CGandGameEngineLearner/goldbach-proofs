import GoldbachBand06Common
import GoldbachBand06Shard53_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr53_32 : Covered 96167781378 96171975682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_33 : Covered 96171975682 96176169986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_34 : Covered 96176169986 96180364290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_35 : Covered 96180364290 96184558594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_36 : Covered 96184558594 96188752898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_37 : Covered 96188752898 96192947202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_38 : Covered 96192947202 96197141506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_39 : Covered 96197141506 96201335810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
