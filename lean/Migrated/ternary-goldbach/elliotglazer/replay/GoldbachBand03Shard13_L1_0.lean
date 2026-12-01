import GoldbachBand03Common
import GoldbachBand03Shard13_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_0 : Covered 28924699650 28928893954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_1 : Covered 28928893954 28933088258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_2 : Covered 28933088258 28937282562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_3 : Covered 28937282562 28941476866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_4 : Covered 28941476866 28945671170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_5 : Covered 28945671170 28949865474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_6 : Covered 28949865474 28954059778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_7 : Covered 28954059778 28958254082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
