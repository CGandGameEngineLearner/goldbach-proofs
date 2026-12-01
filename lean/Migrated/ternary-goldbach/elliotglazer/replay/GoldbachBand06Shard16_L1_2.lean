import GoldbachBand06Common
import GoldbachBand06Shard16_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_16 : Covered 76236448770 76240643074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_17 : Covered 76240643074 76244837378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_18 : Covered 76244837378 76249031682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_19 : Covered 76249031682 76253225986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_20 : Covered 76253225986 76257420290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_21 : Covered 76257420290 76261614594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_22 : Covered 76261614594 76265808898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_23 : Covered 76265808898 76270003202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
