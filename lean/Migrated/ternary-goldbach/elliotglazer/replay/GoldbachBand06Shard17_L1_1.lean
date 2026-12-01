import GoldbachBand06Common
import GoldbachBand06Shard17_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_8 : Covered 76739765250 76743959554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_9 : Covered 76743959554 76748153858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_10 : Covered 76748153858 76752348162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_11 : Covered 76752348162 76756542466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_12 : Covered 76756542466 76760736770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_13 : Covered 76760736770 76764931074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_14 : Covered 76764931074 76769125378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_15 : Covered 76769125378 76773319682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
