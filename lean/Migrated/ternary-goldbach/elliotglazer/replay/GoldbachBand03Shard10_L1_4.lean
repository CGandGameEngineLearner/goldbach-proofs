import GoldbachBand03Common
import GoldbachBand03Shard10_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_32 : Covered 27448304642 27452498946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_33 : Covered 27452498946 27456693250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_34 : Covered 27456693250 27460887554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_35 : Covered 27460887554 27465081858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_36 : Covered 27465081858 27469276162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_37 : Covered 27469276162 27473470466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_38 : Covered 27473470466 27477664770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_39 : Covered 27477664770 27481859074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
