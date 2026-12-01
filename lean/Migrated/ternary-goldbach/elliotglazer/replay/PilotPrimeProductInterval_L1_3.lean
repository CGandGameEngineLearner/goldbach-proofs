import PilotPrimeProductBasis
import PilotPrimeProductInterval_L0_3
namespace SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c192 : Covered 100429194242 100433388546 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r192 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c200 : Covered 100433388546 100437582850 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r200 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c208 : Covered 100437582850 100441777154 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r208 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c216 : Covered 100441777154 100445971458 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r216 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c224 : Covered 100445971458 100450165762 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r224 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c232 : Covered 100450165762 100454360066 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r232 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c240 : Covered 100454360066 100458554370 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r240 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c248 : Covered 100458554370 100462748674 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r248 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.PilotPrimeProduct
