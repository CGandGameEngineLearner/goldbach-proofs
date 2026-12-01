import GoldbachBand04Common
import GoldbachBand04Shard25_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_16 : Covered 45097935874 45102130178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_17 : Covered 45102130178 45106324482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_18 : Covered 45106324482 45110518786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_19 : Covered 45110518786 45114713090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_20 : Covered 45114713090 45118907394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_21 : Covered 45118907394 45123101698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_22 : Covered 45123101698 45127296002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_23 : Covered 45127296002 45131490306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
