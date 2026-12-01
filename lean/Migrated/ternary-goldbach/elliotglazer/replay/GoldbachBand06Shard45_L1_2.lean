import GoldbachBand06Common
import GoldbachBand06Shard45_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr45_16 : Covered 91805705218 91809899522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_17 : Covered 91809899522 91814093826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_18 : Covered 91814093826 91818288130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_19 : Covered 91818288130 91822482434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_20 : Covered 91822482434 91826676738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_21 : Covered 91826676738 91830871042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_22 : Covered 91830871042 91835065346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_23 : Covered 91835065346 91839259650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
