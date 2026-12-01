import GoldbachBand06Common
import GoldbachBand06Shard60_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_0 : Covered 99791660034 99795854338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_1 : Covered 99795854338 99800048642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_2 : Covered 99800048642 99804242946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_3 : Covered 99804242946 99808437250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_4 : Covered 99808437250 99812631554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_5 : Covered 99812631554 99816825858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_6 : Covered 99816825858 99821020162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_7 : Covered 99821020162 99825214466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
