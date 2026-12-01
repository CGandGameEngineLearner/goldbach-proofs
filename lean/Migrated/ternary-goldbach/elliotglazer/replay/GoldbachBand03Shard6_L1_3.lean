import GoldbachBand03Common
import GoldbachBand03Shard6_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_24 : Covered 25267266562 25271460866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_25 : Covered 25271460866 25275655170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_26 : Covered 25275655170 25279849474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_27 : Covered 25279849474 25284043778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_28 : Covered 25284043778 25288238082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_29 : Covered 25288238082 25292432386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_30 : Covered 25292432386 25296626690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_31 : Covered 25296626690 25300820994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
