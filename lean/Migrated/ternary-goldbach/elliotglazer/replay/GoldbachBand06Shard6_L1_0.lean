import GoldbachBand06Common
import GoldbachBand06Shard6_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_0 : Covered 70800630786 70804825090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_1 : Covered 70804825090 70809019394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_2 : Covered 70809019394 70813213698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_3 : Covered 70813213698 70817408002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_4 : Covered 70817408002 70821602306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_5 : Covered 70821602306 70825796610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_6 : Covered 70825796610 70829990914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_7 : Covered 70829990914 70834185218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
