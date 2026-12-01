import GoldbachBand05Common
import GoldbachBand05Shard33_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr33_16 : Covered 63888417794 63892612098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_17 : Covered 63892612098 63896806402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_18 : Covered 63896806402 63901000706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_19 : Covered 63901000706 63905195010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_20 : Covered 63905195010 63909389314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_21 : Covered 63909389314 63913583618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_22 : Covered 63913583618 63917777922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_23 : Covered 63917777922 63921972226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
