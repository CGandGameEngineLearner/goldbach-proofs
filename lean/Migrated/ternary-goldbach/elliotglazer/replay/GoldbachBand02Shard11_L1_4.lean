import GoldbachBand02Common
import GoldbachBand02Shard11_L0_4
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_32 : Covered 21542724610 21546918914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_33 : Covered 21546918914 21551113218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_34 : Covered 21551113218 21555307522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_35 : Covered 21555307522 21559501826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_36 : Covered 21559501826 21563696130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_37 : Covered 21563696130 21567890434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_38 : Covered 21567890434 21572084738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_39 : Covered 21572084738 21576279042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
