import PilotPrimeProductBasis
import ProductRange111200166914Interval_L0_4
namespace SmallGoldbach.ProductRange111200166914
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c256 : Covered 111334384642 111338578946 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r256 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c264 : Covered 111338578946 111342773250 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r264 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c272 : Covered 111342773250 111346967554 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r272 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c280 : Covered 111346967554 111351161858 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r280 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c288 : Covered 111351161858 111355356162 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r288 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c296 : Covered 111355356162 111359550466 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r296 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c304 : Covered 111359550466 111363744770 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r304 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c312 : Covered 111363744770 111367939074 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r312 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange111200166914
