import GoldbachBand04Common
import GoldbachBand04Shard26_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_0 : Covered 45567697922 45571892226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_1 : Covered 45571892226 45576086530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_2 : Covered 45576086530 45580280834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_3 : Covered 45580280834 45584475138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_4 : Covered 45584475138 45588669442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_5 : Covered 45588669442 45592863746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_6 : Covered 45592863746 45597058050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_7 : Covered 45597058050 45601252354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
