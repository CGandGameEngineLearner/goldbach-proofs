import GoldbachBand06Common
import GoldbachBand06Shard60_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_16 : Covered 99858768898 99862963202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_17 : Covered 99862963202 99867157506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_18 : Covered 99867157506 99871351810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_19 : Covered 99871351810 99875546114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_20 : Covered 99875546114 99879740418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_21 : Covered 99879740418 99883934722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_22 : Covered 99883934722 99888129026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_23 : Covered 99888129026 99892323330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
