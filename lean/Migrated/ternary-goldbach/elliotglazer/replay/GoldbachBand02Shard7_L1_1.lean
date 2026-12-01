import GoldbachBand02Common
import GoldbachBand02Shard7_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_8 : Covered 19294577666 19298771970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_9 : Covered 19298771970 19302966274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_10 : Covered 19302966274 19307160578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_11 : Covered 19307160578 19311354882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_12 : Covered 19311354882 19315549186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_13 : Covered 19315549186 19319743490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_14 : Covered 19319743490 19323937794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_15 : Covered 19323937794 19328132098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
