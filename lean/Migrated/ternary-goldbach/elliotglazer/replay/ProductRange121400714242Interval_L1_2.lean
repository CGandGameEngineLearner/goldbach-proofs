import PilotPrimeProductBasis
import ProductRange121400714242Interval_L0_2
namespace SmallGoldbach.ProductRange121400714242
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c128 : Covered 121467823106 121472017410 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c136 : Covered 121472017410 121476211714 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r136 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c144 : Covered 121476211714 121480406018 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r144 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c152 : Covered 121480406018 121484600322 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r152 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c160 : Covered 121484600322 121488794626 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r160 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c168 : Covered 121488794626 121492988930 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c176 : Covered 121492988930 121497183234 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r176 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c184 : Covered 121497183234 121501377538 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r184 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange121400714242
