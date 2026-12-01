import PilotPrimeProductBasis
import ProductRange110126425090Interval_L0_4
namespace SmallGoldbach.ProductRange110126425090
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c256 : Covered 110260642818 110264837122 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r256 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c264 : Covered 110264837122 110269031426 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r264 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c272 : Covered 110269031426 110273225730 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r272 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c280 : Covered 110273225730 110277420034 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r280 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c288 : Covered 110277420034 110281614338 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r288 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c296 : Covered 110281614338 110285808642 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r296 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c304 : Covered 110285808642 110290002946 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r304 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c312 : Covered 110290002946 110294197250 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r312 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange110126425090
