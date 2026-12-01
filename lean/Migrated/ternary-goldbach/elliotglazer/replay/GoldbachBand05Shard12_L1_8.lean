import GoldbachBand05Common
import GoldbachBand05Shard12_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_64 : Covered 52815455234 52819649538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_65 : Covered 52819649538 52823843842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_66 : Covered 52823843842 52828038146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_67 : Covered 52828038146 52832232450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_68 : Covered 52832232450 52836426754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_69 : Covered 52836426754 52840621058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_70 : Covered 52840621058 52844815362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_71 : Covered 52844815362 52849009666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
