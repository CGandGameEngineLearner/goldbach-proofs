import GoldbachBand03Common
import GoldbachBand03Shard7_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_0 : Covered 25703474178 25707668482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_1 : Covered 25707668482 25711862786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_2 : Covered 25711862786 25716057090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_3 : Covered 25716057090 25720251394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_4 : Covered 25720251394 25724445698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_5 : Covered 25724445698 25728640002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_6 : Covered 25728640002 25732834306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_7 : Covered 25732834306 25737028610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
