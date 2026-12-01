import GoldbachBand04Common
import GoldbachBand04Shard21_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_16 : Covered 42950452226 42954646530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_17 : Covered 42954646530 42958840834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_18 : Covered 42958840834 42963035138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_19 : Covered 42963035138 42967229442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_20 : Covered 42967229442 42971423746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_21 : Covered 42971423746 42975618050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_22 : Covered 42975618050 42979812354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_23 : Covered 42979812354 42984006658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
