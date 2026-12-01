import PilotPrimeProductBasis
import ProductRange128380036098Interval_L0_4
namespace SmallGoldbach.ProductRange128380036098
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c256 : Covered 128514253826 128518448130 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r256 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c264 : Covered 128518448130 128522642434 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r264 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c272 : Covered 128522642434 128526836738 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r272 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c280 : Covered 128526836738 128531031042 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r280 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c288 : Covered 128531031042 128535225346 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r288 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c296 : Covered 128535225346 128539419650 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r296 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c304 : Covered 128539419650 128543613954 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r304 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c312 : Covered 128543613954 128547808258 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r312 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange128380036098
