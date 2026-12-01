import WideSource22
import PilotPrimeProductBasis
import ProductRange384467461122Interval_L0_2
namespace SmallGoldbach.ProductRange384467461122
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c128 : Covered 385541202946 385608311810 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c136 : Covered 385608311810 385675420674 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r136 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c144 : Covered 385675420674 385742529538 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r144 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c152 : Covered 385742529538 385809638402 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r152 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c160 : Covered 385809638402 385876747266 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r160 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c168 : Covered 385876747266 385943856130 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c176 : Covered 385943856130 386010964994 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r176 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c184 : Covered 386010964994 386078073858 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r184 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange384467461122
