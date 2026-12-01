import WideSource20
import PilotPrimeProductBasis
import WideProbe20Interval_L0_2
namespace SmallGoldbach.WideProbe20
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c128 : Covered 267698037762 267714814978 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c136 : Covered 267714814978 267731592194 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r136 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c144 : Covered 267731592194 267748369410 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r144 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c152 : Covered 267748369410 267765146626 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r152 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c160 : Covered 267765146626 267781923842 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r160 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c168 : Covered 267781923842 267798701058 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c176 : Covered 267798701058 267815478274 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r176 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c184 : Covered 267815478274 267832255490 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r184 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.WideProbe20
