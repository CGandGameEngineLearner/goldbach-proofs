import GoldbachBand03Common
import GoldbachBand03Shard3_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_16 : Covered 23623099394 23627293698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_17 : Covered 23627293698 23631488002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_18 : Covered 23631488002 23635682306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_19 : Covered 23635682306 23639876610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_20 : Covered 23639876610 23644070914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_21 : Covered 23644070914 23648265218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_22 : Covered 23648265218 23652459522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_23 : Covered 23652459522 23656653826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
