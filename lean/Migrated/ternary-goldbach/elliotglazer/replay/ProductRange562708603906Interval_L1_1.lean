import WideSource20
import PilotPrimeProductBasis
import ProductRange562708603906Interval_L0_1
namespace SmallGoldbach.ProductRange562708603906
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 562842821634 562859598850 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 562859598850 562876376066 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 562876376066 562893153282 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 562893153282 562909930498 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 562909930498 562926707714 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 562926707714 562943484930 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 562943484930 562960262146 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 562960262146 562977039362 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange562708603906
