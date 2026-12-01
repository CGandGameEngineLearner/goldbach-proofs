import PilotPrimeProductBasis
import ProductHighInterval_L0_3
namespace SmallGoldbach.ProductHigh
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c192 : Covered 564350003094 564354197398 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r192 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c200 : Covered 564354197398 564358391702 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r200 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c208 : Covered 564358391702 564362586006 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r208 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c216 : Covered 564362586006 564366780310 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r216 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c224 : Covered 564366780310 564370974614 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r224 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c232 : Covered 564370974614 564375168918 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r232 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c240 : Covered 564375168918 564379363222 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r240 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c248 : Covered 564379363222 564383557526 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r248 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductHigh
