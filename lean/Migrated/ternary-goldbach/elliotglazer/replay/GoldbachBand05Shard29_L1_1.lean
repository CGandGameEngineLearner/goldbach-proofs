import GoldbachBand05Common
import GoldbachBand05Shard29_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr29_8 : Covered 61707379714 61711574018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_9 : Covered 61711574018 61715768322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_10 : Covered 61715768322 61719962626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_11 : Covered 61719962626 61724156930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_12 : Covered 61724156930 61728351234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_13 : Covered 61728351234 61732545538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_14 : Covered 61732545538 61736739842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_15 : Covered 61736739842 61740934146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
