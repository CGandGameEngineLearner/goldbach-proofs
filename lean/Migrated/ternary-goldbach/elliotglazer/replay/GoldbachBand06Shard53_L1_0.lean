import GoldbachBand06Common
import GoldbachBand06Shard53_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr53_0 : Covered 96033563650 96037757954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_1 : Covered 96037757954 96041952258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_2 : Covered 96041952258 96046146562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_3 : Covered 96046146562 96050340866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_4 : Covered 96050340866 96054535170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_5 : Covered 96054535170 96058729474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_6 : Covered 96058729474 96062923778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr53_7 : Covered 96062923778 96067118082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r53_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
