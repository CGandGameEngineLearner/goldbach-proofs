import GoldbachBand05Common
import GoldbachBand05Shard23_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_16 : Covered 58519708674 58523902978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_17 : Covered 58523902978 58528097282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_18 : Covered 58528097282 58532291586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_19 : Covered 58532291586 58536485890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_20 : Covered 58536485890 58540680194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_21 : Covered 58540680194 58544874498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_22 : Covered 58544874498 58549068802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_23 : Covered 58549068802 58553263106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
