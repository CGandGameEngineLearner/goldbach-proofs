import GoldbachBand06Common
import GoldbachBand06Shard12_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_16 : Covered 74088965122 74093159426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_17 : Covered 74093159426 74097353730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_18 : Covered 74097353730 74101548034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_19 : Covered 74101548034 74105742338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_20 : Covered 74105742338 74109936642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_21 : Covered 74109936642 74114130946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_22 : Covered 74114130946 74118325250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_23 : Covered 74118325250 74122519554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
