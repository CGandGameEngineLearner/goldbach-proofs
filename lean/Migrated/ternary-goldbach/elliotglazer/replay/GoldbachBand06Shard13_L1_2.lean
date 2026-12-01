import GoldbachBand06Common
import GoldbachBand06Shard13_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_16 : Covered 74625836034 74630030338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_17 : Covered 74630030338 74634224642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_18 : Covered 74634224642 74638418946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_19 : Covered 74638418946 74642613250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_20 : Covered 74642613250 74646807554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_21 : Covered 74646807554 74651001858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_22 : Covered 74651001858 74655196162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_23 : Covered 74655196162 74659390466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
