import GoldbachBand06Common
import GoldbachBand06Shard26_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_8 : Covered 81571603458 81575797762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_9 : Covered 81575797762 81579992066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_10 : Covered 81579992066 81584186370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_11 : Covered 81584186370 81588380674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_12 : Covered 81588380674 81592574978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_13 : Covered 81592574978 81596769282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_14 : Covered 81596769282 81600963586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_15 : Covered 81600963586 81605157890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
