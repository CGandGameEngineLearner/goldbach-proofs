import GoldbachBand03Common
import GoldbachBand03Shard16_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_24 : Covered 30635975682 30640169986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_25 : Covered 30640169986 30644364290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_26 : Covered 30644364290 30648558594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_27 : Covered 30648558594 30652752898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_28 : Covered 30652752898 30656947202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_29 : Covered 30656947202 30661141506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_30 : Covered 30661141506 30665335810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_31 : Covered 30665335810 30669530114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
