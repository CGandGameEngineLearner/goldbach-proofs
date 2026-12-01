import GoldbachBand02Common
import GoldbachBand02Shard4_L0_5
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_40 : Covered 17818182658 17822376962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_41 : Covered 17822376962 17826571266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_42 : Covered 17826571266 17830765570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_43 : Covered 17830765570 17834959874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_44 : Covered 17834959874 17839154178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_45 : Covered 17839154178 17843348482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_46 : Covered 17843348482 17847542786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_47 : Covered 17847542786 17851737090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
