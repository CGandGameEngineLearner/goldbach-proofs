import GoldbachBand05Common
import GoldbachBand05Shard38_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_40 : Covered 66673435650 66677629954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_41 : Covered 66677629954 66681824258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_42 : Covered 66681824258 66686018562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_43 : Covered 66686018562 66690212866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_44 : Covered 66690212866 66694407170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_45 : Covered 66694407170 66698601474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_46 : Covered 66698601474 66702795778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_47 : Covered 66702795778 66706990082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
