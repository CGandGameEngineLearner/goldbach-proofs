import GoldbachBand03Common
import GoldbachBand03Shard12_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_8 : Covered 28421383170 28425577474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_9 : Covered 28425577474 28429771778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_10 : Covered 28429771778 28433966082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_11 : Covered 28433966082 28438160386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_12 : Covered 28438160386 28442354690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_13 : Covered 28442354690 28446548994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_14 : Covered 28446548994 28450743298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_15 : Covered 28450743298 28454937602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
