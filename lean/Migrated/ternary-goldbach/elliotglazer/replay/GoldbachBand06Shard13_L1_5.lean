import GoldbachBand06Common
import GoldbachBand06Shard13_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_40 : Covered 74726499330 74730693634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_41 : Covered 74730693634 74734887938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_42 : Covered 74734887938 74739082242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_43 : Covered 74739082242 74743276546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_44 : Covered 74743276546 74747470850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_45 : Covered 74747470850 74751665154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_46 : Covered 74751665154 74755859458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_47 : Covered 74755859458 74760053762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
