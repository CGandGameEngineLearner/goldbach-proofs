import GoldbachBand06Common
import GoldbachBand06Shard7_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_16 : Covered 71404610562 71408804866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_17 : Covered 71408804866 71412999170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_18 : Covered 71412999170 71417193474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_19 : Covered 71417193474 71421387778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_20 : Covered 71421387778 71425582082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_21 : Covered 71425582082 71429776386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_22 : Covered 71429776386 71433970690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_23 : Covered 71433970690 71438164994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
