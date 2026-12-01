import GoldbachBand04Common
import GoldbachBand04Shard15_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_8 : Covered 39695672322 39699866626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_9 : Covered 39699866626 39704060930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_10 : Covered 39704060930 39708255234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_11 : Covered 39708255234 39712449538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_12 : Covered 39712449538 39716643842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_13 : Covered 39716643842 39720838146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_14 : Covered 39720838146 39725032450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_15 : Covered 39725032450 39729226754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
