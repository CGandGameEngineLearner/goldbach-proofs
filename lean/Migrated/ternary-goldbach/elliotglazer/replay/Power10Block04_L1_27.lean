import Power10Common
import Power10Block04_L0_27
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11328 : Covered 5939134470 5943328774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11336 : Covered 5943328774 5947523078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11344 : Covered 5947523078 5951717382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11352 : Covered 5951717382 5955911686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11360 : Covered 5955911686 5960105990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11368 : Covered 5960105990 5964300294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11376 : Covered 5964300294 5968494598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11384 : Covered 5968494598 5972688902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
