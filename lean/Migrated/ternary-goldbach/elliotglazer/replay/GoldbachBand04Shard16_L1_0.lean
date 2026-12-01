import GoldbachBand04Common
import GoldbachBand04Shard16_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_0 : Covered 40198988802 40203183106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_1 : Covered 40203183106 40207377410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_2 : Covered 40207377410 40211571714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_3 : Covered 40211571714 40215766018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_4 : Covered 40215766018 40219960322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_5 : Covered 40219960322 40224154626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_6 : Covered 40224154626 40228348930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_7 : Covered 40228348930 40232543234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
