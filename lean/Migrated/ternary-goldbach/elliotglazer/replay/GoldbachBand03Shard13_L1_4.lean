import GoldbachBand03Common
import GoldbachBand03Shard13_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_32 : Covered 29058917378 29063111682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_33 : Covered 29063111682 29067305986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_34 : Covered 29067305986 29071500290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_35 : Covered 29071500290 29075694594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_36 : Covered 29075694594 29079888898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_37 : Covered 29079888898 29084083202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_38 : Covered 29084083202 29088277506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_39 : Covered 29088277506 29092471810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
