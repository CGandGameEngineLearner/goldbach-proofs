import GoldbachBand05Common
import GoldbachBand05Shard25_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_16 : Covered 59593450498 59597644802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_17 : Covered 59597644802 59601839106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_18 : Covered 59601839106 59606033410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_19 : Covered 59606033410 59610227714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_20 : Covered 59610227714 59614422018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_21 : Covered 59614422018 59618616322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_22 : Covered 59618616322 59622810626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_23 : Covered 59622810626 59627004930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
