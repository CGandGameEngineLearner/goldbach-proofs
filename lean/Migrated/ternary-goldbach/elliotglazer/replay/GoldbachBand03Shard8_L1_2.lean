import GoldbachBand03Common
import GoldbachBand03Shard8_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_16 : Covered 26307453954 26311648258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_17 : Covered 26311648258 26315842562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_18 : Covered 26315842562 26320036866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_19 : Covered 26320036866 26324231170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_20 : Covered 26324231170 26328425474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_21 : Covered 26328425474 26332619778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_22 : Covered 26332619778 26336814082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_23 : Covered 26336814082 26341008386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
