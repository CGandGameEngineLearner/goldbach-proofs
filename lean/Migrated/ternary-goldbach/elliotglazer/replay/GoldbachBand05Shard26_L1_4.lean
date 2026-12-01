import GoldbachBand05Common
import GoldbachBand05Shard26_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_32 : Covered 60197430274 60201624578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_33 : Covered 60201624578 60205818882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_34 : Covered 60205818882 60210013186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_35 : Covered 60210013186 60214207490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_36 : Covered 60214207490 60218401794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_37 : Covered 60218401794 60222596098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_38 : Covered 60222596098 60226790402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_39 : Covered 60226790402 60230984706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
