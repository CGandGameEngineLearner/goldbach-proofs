import GoldbachBand06Common
import GoldbachBand06Shard25_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_64 : Covered 81269613570 81273807874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_65 : Covered 81273807874 81278002178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_66 : Covered 81278002178 81282196482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_67 : Covered 81282196482 81286390786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_68 : Covered 81286390786 81290585090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_69 : Covered 81290585090 81294779394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_70 : Covered 81294779394 81298973698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_71 : Covered 81298973698 81303168002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
