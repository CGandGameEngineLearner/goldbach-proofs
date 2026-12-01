import GoldbachBand02Common
import GoldbachBand02Shard3_L0_5
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_40 : Covered 17281311746 17285506050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_41 : Covered 17285506050 17289700354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_42 : Covered 17289700354 17293894658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_43 : Covered 17293894658 17298088962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_44 : Covered 17298088962 17302283266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_45 : Covered 17302283266 17306477570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_46 : Covered 17306477570 17310671874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_47 : Covered 17310671874 17314866178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
