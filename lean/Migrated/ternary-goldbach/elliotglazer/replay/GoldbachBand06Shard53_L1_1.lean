import GoldbachBand06Common
import GoldbachBand06Shard53_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr53_8 : Covered 96067118082 96071312386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_9 : Covered 96071312386 96075506690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_10 : Covered 96075506690 96079700994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_11 : Covered 96079700994 96083895298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_12 : Covered 96083895298 96088089602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_13 : Covered 96088089602 96092283906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_14 : Covered 96092283906 96096478210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_15 : Covered 96096478210 96100672514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
