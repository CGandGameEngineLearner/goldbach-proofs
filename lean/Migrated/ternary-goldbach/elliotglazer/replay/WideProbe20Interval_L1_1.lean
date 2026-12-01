import WideSource20
import PilotPrimeProductBasis
import WideProbe20Interval_L0_1
namespace SmallGoldbach.WideProbe20
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 267563820034 267580597250 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 267580597250 267597374466 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 267597374466 267614151682 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 267614151682 267630928898 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 267630928898 267647706114 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 267647706114 267664483330 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 267664483330 267681260546 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 267681260546 267698037762 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.WideProbe20
