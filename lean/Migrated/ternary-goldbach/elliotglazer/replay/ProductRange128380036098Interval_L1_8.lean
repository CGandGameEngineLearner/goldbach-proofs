import PilotPrimeProductBasis
import ProductRange128380036098Interval_L0_8
namespace SmallGoldbach.ProductRange128380036098
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c512 : Covered 128648471554 128652665858 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r512 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c520 : Covered 128652665858 128656860162 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r520 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c528 : Covered 128656860162 128661054466 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r528 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c536 : Covered 128661054466 128665248770 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r536 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c544 : Covered 128665248770 128669443074 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r544 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c552 : Covered 128669443074 128673637378 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r552 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c560 : Covered 128673637378 128677831682 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r560 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c568 : Covered 128677831682 128682025986 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r568 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange128380036098
