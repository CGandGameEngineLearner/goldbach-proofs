import GoldbachBand02Common
import GoldbachBand02Shard7_L0_4
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_32 : Covered 19395240962 19399435266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_33 : Covered 19399435266 19403629570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_34 : Covered 19403629570 19407823874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_35 : Covered 19407823874 19412018178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_36 : Covered 19412018178 19416212482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_37 : Covered 19416212482 19420406786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_38 : Covered 19420406786 19424601090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_39 : Covered 19424601090 19428795394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
