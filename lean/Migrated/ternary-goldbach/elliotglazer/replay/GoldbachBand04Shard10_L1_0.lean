import GoldbachBand04Common
import GoldbachBand04Shard10_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_0 : Covered 36977763330 36981957634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_1 : Covered 36981957634 36986151938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_2 : Covered 36986151938 36990346242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_3 : Covered 36990346242 36994540546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_4 : Covered 36994540546 36998734850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_5 : Covered 36998734850 37002929154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_6 : Covered 37002929154 37007123458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_7 : Covered 37007123458 37011317762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
