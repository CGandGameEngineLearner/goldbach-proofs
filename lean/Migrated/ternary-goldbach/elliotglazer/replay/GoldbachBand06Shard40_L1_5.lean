import GoldbachBand06Common
import GoldbachBand06Shard40_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr40_40 : Covered 89222013954 89226208258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_41 : Covered 89226208258 89230402562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_42 : Covered 89230402562 89234596866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_43 : Covered 89234596866 89238791170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_44 : Covered 89238791170 89242985474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_45 : Covered 89242985474 89247179778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_46 : Covered 89247179778 89251374082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_47 : Covered 89251374082 89255568386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
