import WideSource22
import PilotPrimeProductBasis
import ProductRange210521285634Interval_L0_1
namespace SmallGoldbach.ProductRange210521285634
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 211058156546 211125265410 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 211125265410 211192374274 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 211192374274 211259483138 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 211259483138 211326592002 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 211326592002 211393700866 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 211393700866 211460809730 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 211460809730 211527918594 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 211527918594 211595027458 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange210521285634
