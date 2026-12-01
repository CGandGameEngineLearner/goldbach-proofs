import GoldbachBand06Common
import GoldbachBand06Shard38_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_32 : Covered 88114717698 88118912002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_33 : Covered 88118912002 88123106306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_34 : Covered 88123106306 88127300610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_35 : Covered 88127300610 88131494914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_36 : Covered 88131494914 88135689218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_37 : Covered 88135689218 88139883522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_38 : Covered 88139883522 88144077826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_39 : Covered 88144077826 88148272130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
