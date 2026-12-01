import PilotPrimeProductBasis
import ProductRange104220845058Interval_L0_0
namespace SmallGoldbach.ProductRange104220845058
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c0 : Covered 104220845058 104225039362 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c8 : Covered 104225039362 104229233666 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c16 : Covered 104229233666 104233427970 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c24 : Covered 104233427970 104237622274 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c32 : Covered 104237622274 104241816578 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c40 : Covered 104241816578 104246010882 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c48 : Covered 104246010882 104250205186 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c56 : Covered 104250205186 104254399490 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange104220845058
