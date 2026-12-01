import Power10Common
import Power10Block03_L0_34
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9376 : Covered 4915724294 4919918598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9384 : Covered 4919918598 4924112902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9392 : Covered 4924112902 4928307206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9400 : Covered 4928307206 4932501510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9408 : Covered 4932501510 4936695814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9416 : Covered 4936695814 4940890118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9424 : Covered 4940890118 4945084422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9432 : Covered 4945084422 4949278726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
