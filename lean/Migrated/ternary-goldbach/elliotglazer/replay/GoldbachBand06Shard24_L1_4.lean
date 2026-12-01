import GoldbachBand06Common
import GoldbachBand06Shard24_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_32 : Covered 80598524930 80602719234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_33 : Covered 80602719234 80606913538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_34 : Covered 80606913538 80611107842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_35 : Covered 80611107842 80615302146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_36 : Covered 80615302146 80619496450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_37 : Covered 80619496450 80623690754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_38 : Covered 80623690754 80627885058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_39 : Covered 80627885058 80632079362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
