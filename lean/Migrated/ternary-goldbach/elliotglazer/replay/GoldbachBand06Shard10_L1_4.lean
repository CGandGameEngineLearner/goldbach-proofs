import GoldbachBand06Common
import GoldbachBand06Shard10_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_32 : Covered 73082332162 73086526466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_33 : Covered 73086526466 73090720770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_34 : Covered 73090720770 73094915074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_35 : Covered 73094915074 73099109378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_36 : Covered 73099109378 73103303682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_37 : Covered 73103303682 73107497986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_38 : Covered 73107497986 73111692290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_39 : Covered 73111692290 73115886594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
