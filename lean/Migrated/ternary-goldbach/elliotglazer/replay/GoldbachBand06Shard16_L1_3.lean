import GoldbachBand06Common
import GoldbachBand06Shard16_L0_3
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_24 : Covered 76270003202 76274197506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_25 : Covered 76274197506 76278391810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_26 : Covered 76278391810 76282586114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_27 : Covered 76282586114 76286780418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_28 : Covered 76286780418 76290974722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_29 : Covered 76290974722 76295169026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_30 : Covered 76295169026 76299363330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_31 : Covered 76299363330 76303557634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
