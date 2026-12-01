import WideSource22
import PilotPrimeProductBasis
import ProductRange384467461122Interval_L0_1
namespace SmallGoldbach.ProductRange384467461122
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 385004332034 385071440898 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 385071440898 385138549762 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 385138549762 385205658626 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 385205658626 385272767490 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 385272767490 385339876354 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 385339876354 385406985218 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 385406985218 385474094082 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 385474094082 385541202946 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange384467461122
