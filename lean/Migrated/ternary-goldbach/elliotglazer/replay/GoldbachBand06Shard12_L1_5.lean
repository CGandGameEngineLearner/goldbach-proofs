import GoldbachBand06Common
import GoldbachBand06Shard12_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_40 : Covered 74189628418 74193822722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_41 : Covered 74193822722 74198017026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_42 : Covered 74198017026 74202211330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_43 : Covered 74202211330 74206405634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_44 : Covered 74206405634 74210599938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_45 : Covered 74210599938 74214794242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_46 : Covered 74214794242 74218988546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_47 : Covered 74218988546 74223182850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
