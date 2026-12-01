import GoldbachBand05Common
import GoldbachBand05Shard20_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_8 : Covered 56875541506 56879735810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_9 : Covered 56879735810 56883930114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_10 : Covered 56883930114 56888124418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_11 : Covered 56888124418 56892318722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_12 : Covered 56892318722 56896513026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_13 : Covered 56896513026 56900707330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_14 : Covered 56900707330 56904901634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_15 : Covered 56904901634 56909095938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
