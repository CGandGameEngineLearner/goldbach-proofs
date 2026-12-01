import GoldbachBand06Common
import GoldbachBand06Shard32_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_40 : Covered 84927046658 84931240962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_41 : Covered 84931240962 84935435266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_42 : Covered 84935435266 84939629570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_43 : Covered 84939629570 84943823874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_44 : Covered 84943823874 84948018178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_45 : Covered 84948018178 84952212482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_46 : Covered 84952212482 84956406786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_47 : Covered 84956406786 84960601090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
