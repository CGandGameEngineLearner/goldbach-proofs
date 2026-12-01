import GoldbachBand06Common
import GoldbachBand06Shard23_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_80 : Covered 80262980610 80267174914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_81 : Covered 80267174914 80271369218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_82 : Covered 80271369218 80275563522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_83 : Covered 80275563522 80279757826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_84 : Covered 80279757826 80283952130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_85 : Covered 80283952130 80288146434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_86 : Covered 80288146434 80292340738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_87 : Covered 80292340738 80296535042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
