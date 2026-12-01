import GoldbachBand05Common
import GoldbachBand05Shard23_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_0 : Covered 58452599810 58456794114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_1 : Covered 58456794114 58460988418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_2 : Covered 58460988418 58465182722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_3 : Covered 58465182722 58469377026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_4 : Covered 58469377026 58473571330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_5 : Covered 58473571330 58477765634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_6 : Covered 58477765634 58481959938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_7 : Covered 58481959938 58486154242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
