import PilotPrimeProductBasis
import ProductRange121400714242Interval_L0_0
namespace SmallGoldbach.ProductRange121400714242
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c0 : Covered 121400714242 121404908546 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c8 : Covered 121404908546 121409102850 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c16 : Covered 121409102850 121413297154 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c24 : Covered 121413297154 121417491458 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c32 : Covered 121417491458 121421685762 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c40 : Covered 121421685762 121425880066 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c48 : Covered 121425880066 121430074370 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c56 : Covered 121430074370 121434268674 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange121400714242
