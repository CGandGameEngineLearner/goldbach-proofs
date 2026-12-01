import WideSource20
import PilotPrimeProductBasis
import ProductRange160592290818Interval_L0_1
namespace SmallGoldbach.ProductRange160592290818
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 160726508546 160743285762 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 160743285762 160760062978 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 160760062978 160776840194 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 160776840194 160793617410 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 160793617410 160810394626 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 160810394626 160827171842 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 160827171842 160843949058 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 160843949058 160860726274 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange160592290818
