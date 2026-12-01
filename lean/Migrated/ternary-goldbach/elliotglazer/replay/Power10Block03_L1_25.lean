import Power10Common
import Power10Block03_L0_25
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part8800 : Covered 4613734406 4617928710 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8800
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8808 : Covered 4617928710 4622123014 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8808
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8816 : Covered 4622123014 4626317318 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8816
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8824 : Covered 4626317318 4630511622 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8824
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8832 : Covered 4630511622 4634705926 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8832
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8840 : Covered 4634705926 4638900230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8848 : Covered 4638900230 4643094534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part8856 : Covered 4643094534 4647288838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows8856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
