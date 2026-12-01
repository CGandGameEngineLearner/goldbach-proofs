import GoldbachBand06Common
import GoldbachBand06Shard12_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_24 : Covered 74122519554 74126713858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_25 : Covered 74126713858 74130908162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_26 : Covered 74130908162 74135102466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_27 : Covered 74135102466 74139296770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_28 : Covered 74139296770 74143491074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_29 : Covered 74143491074 74147685378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_30 : Covered 74147685378 74151879682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_31 : Covered 74151879682 74156073986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
