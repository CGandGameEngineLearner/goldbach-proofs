import GoldbachBand06Common
import GoldbachBand06Shard15_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_16 : Covered 75699577858 75703772162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_17 : Covered 75703772162 75707966466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_18 : Covered 75707966466 75712160770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_19 : Covered 75712160770 75716355074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_20 : Covered 75716355074 75720549378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_21 : Covered 75720549378 75724743682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_22 : Covered 75724743682 75728937986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_23 : Covered 75728937986 75733132290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
