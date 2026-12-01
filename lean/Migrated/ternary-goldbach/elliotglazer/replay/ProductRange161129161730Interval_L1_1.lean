import WideSource22
import PilotPrimeProductBasis
import ProductRange161129161730Interval_L0_1
namespace SmallGoldbach.ProductRange161129161730
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 161666032642 161733141506 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 161733141506 161800250370 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 161800250370 161867359234 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 161867359234 161934468098 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 161934468098 162001576962 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 162001576962 162068685826 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 162068685826 162135794690 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 162135794690 162202903554 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange161129161730
