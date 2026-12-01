import GoldbachBand06Common
import GoldbachBand06Shard5_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_8 : Covered 70297314306 70301508610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_9 : Covered 70301508610 70305702914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_10 : Covered 70305702914 70309897218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_11 : Covered 70309897218 70314091522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_12 : Covered 70314091522 70318285826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_13 : Covered 70318285826 70322480130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_14 : Covered 70322480130 70326674434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_15 : Covered 70326674434 70330868738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
