import GoldbachBand06Common
import GoldbachBand06Shard45_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr45_8 : Covered 91772150786 91776345090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_9 : Covered 91776345090 91780539394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_10 : Covered 91780539394 91784733698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_11 : Covered 91784733698 91788928002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_12 : Covered 91788928002 91793122306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_13 : Covered 91793122306 91797316610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_14 : Covered 91797316610 91801510914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_15 : Covered 91801510914 91805705218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
