import GoldbachBand02Common
import GoldbachBand02Shard11_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_64 : Covered 21676942338 21681136642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_65 : Covered 21681136642 21685330946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_66 : Covered 21685330946 21689525250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_67 : Covered 21689525250 21693719554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_68 : Covered 21693719554 21697913858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_69 : Covered 21697913858 21702108162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_70 : Covered 21702108162 21706302466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_71 : Covered 21706302466 21710496770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
