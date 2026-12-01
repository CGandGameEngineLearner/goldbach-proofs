import GoldbachBand06Common
import GoldbachBand06Shard16_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_40 : Covered 76337112066 76341306370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_41 : Covered 76341306370 76345500674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_42 : Covered 76345500674 76349694978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_43 : Covered 76349694978 76353889282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_44 : Covered 76353889282 76358083586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_45 : Covered 76358083586 76362277890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_46 : Covered 76362277890 76366472194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_47 : Covered 76366472194 76370666498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
