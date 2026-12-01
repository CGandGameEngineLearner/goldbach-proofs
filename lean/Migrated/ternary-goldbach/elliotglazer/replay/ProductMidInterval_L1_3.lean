import PilotPrimeProductBasis
import ProductMidInterval_L0_3
namespace SmallGoldbach.ProductMid
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c192 : Covered 332491646978 332495841282 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r192 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c200 : Covered 332495841282 332500035586 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r200 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c208 : Covered 332500035586 332504229890 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r208 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c216 : Covered 332504229890 332508424194 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r216 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c224 : Covered 332508424194 332512618498 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r224 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c232 : Covered 332512618498 332516812802 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r232 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c240 : Covered 332516812802 332521007106 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r240 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c248 : Covered 332521007106 332525201410 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r248 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductMid
