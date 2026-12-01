import WideSource22
import PilotPrimeProductBasis
import ProductRange440302035970Interval_L0_1
namespace SmallGoldbach.ProductRange440302035970
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 440838906882 440906015746 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 440906015746 440973124610 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 440973124610 441040233474 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 441040233474 441107342338 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 441107342338 441174451202 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 441174451202 441241560066 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 441241560066 441308668930 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 441308668930 441375777794 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange440302035970
