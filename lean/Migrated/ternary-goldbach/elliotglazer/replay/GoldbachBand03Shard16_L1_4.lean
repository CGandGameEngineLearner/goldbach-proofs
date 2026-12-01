import GoldbachBand03Common
import GoldbachBand03Shard16_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_32 : Covered 30669530114 30673724418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_33 : Covered 30673724418 30677918722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_34 : Covered 30677918722 30682113026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_35 : Covered 30682113026 30686307330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_36 : Covered 30686307330 30690501634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_37 : Covered 30690501634 30694695938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_38 : Covered 30694695938 30698890242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_39 : Covered 30698890242 30703084546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
