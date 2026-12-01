import GoldbachBand06Common
import GoldbachBand06Shard11_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_80 : Covered 73820529666 73824723970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_81 : Covered 73824723970 73828918274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_82 : Covered 73828918274 73833112578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_83 : Covered 73833112578 73837306882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_84 : Covered 73837306882 73841501186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_85 : Covered 73841501186 73845695490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_86 : Covered 73845695490 73849889794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_87 : Covered 73849889794 73854084098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
