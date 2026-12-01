import PilotPrimeProductBasis
import ProductHighInterval_L0_2
namespace SmallGoldbach.ProductHigh
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c128 : Covered 564316448662 564320642966 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c136 : Covered 564320642966 564324837270 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r136 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c144 : Covered 564324837270 564329031574 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r144 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c152 : Covered 564329031574 564333225878 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r152 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c160 : Covered 564333225878 564337420182 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r160 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c168 : Covered 564337420182 564341614486 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c176 : Covered 564341614486 564345808790 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r176 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c184 : Covered 564345808790 564350003094 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r184 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductHigh
