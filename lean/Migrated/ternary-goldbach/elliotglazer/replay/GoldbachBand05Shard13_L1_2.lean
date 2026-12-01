import GoldbachBand05Common
import GoldbachBand05Shard13_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_16 : Covered 53150999554 53155193858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_17 : Covered 53155193858 53159388162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_18 : Covered 53159388162 53163582466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_19 : Covered 53163582466 53167776770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_20 : Covered 53167776770 53171971074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_21 : Covered 53171971074 53176165378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_22 : Covered 53176165378 53180359682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_23 : Covered 53180359682 53184553986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
