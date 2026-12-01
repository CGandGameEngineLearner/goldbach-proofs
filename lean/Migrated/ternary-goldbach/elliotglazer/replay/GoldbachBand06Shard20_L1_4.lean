import GoldbachBand06Common
import GoldbachBand06Shard20_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_32 : Covered 78451041282 78455235586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_33 : Covered 78455235586 78459429890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_34 : Covered 78459429890 78463624194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_35 : Covered 78463624194 78467818498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_36 : Covered 78467818498 78472012802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_37 : Covered 78472012802 78476207106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_38 : Covered 78476207106 78480401410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_39 : Covered 78480401410 78484595714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
