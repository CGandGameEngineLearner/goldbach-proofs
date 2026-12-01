import GoldbachBand04Common
import GoldbachBand04Shard13_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_40 : Covered 38756148226 38760342530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_41 : Covered 38760342530 38764536834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_42 : Covered 38764536834 38768731138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_43 : Covered 38768731138 38772925442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_44 : Covered 38772925442 38777119746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_45 : Covered 38777119746 38781314050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_46 : Covered 38781314050 38785508354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_47 : Covered 38785508354 38789702658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
