import GoldbachBand06Common
import GoldbachBand06Shard2_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_16 : Covered 68720256002 68724450306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_17 : Covered 68724450306 68728644610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_18 : Covered 68728644610 68732838914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_19 : Covered 68732838914 68737033218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_20 : Covered 68737033218 68741227522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_21 : Covered 68741227522 68745421826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_22 : Covered 68745421826 68749616130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_23 : Covered 68749616130 68753810434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
