import GoldbachBand01Common
import GoldbachBand01Shard3_L0_8
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_64 : Covered 13087007746 13091202050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_65 : Covered 13091202050 13095396354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_66 : Covered 13095396354 13099590658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_67 : Covered 13099590658 13103784962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_68 : Covered 13103784962 13107979266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_69 : Covered 13107979266 13112173570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_70 : Covered 13112173570 13116367874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_71 : Covered 13116367874 13120562178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
