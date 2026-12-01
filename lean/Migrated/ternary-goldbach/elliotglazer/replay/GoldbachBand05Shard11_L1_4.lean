import GoldbachBand05Common
import GoldbachBand05Shard11_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_32 : Covered 52144366594 52148560898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_33 : Covered 52148560898 52152755202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_34 : Covered 52152755202 52156949506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_35 : Covered 52156949506 52161143810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_36 : Covered 52161143810 52165338114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_37 : Covered 52165338114 52169532418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_38 : Covered 52169532418 52173726722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_39 : Covered 52173726722 52177921026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
