import GoldbachBand06Common
import GoldbachBand06Shard32_L0_6
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_48 : Covered 84960601090 84964795394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_49 : Covered 84964795394 84968989698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_50 : Covered 84968989698 84973184002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_51 : Covered 84973184002 84977378306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_52 : Covered 84977378306 84981572610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_53 : Covered 84981572610 84985766914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_54 : Covered 84985766914 84989961218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_55 : Covered 84989961218 84994155522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
