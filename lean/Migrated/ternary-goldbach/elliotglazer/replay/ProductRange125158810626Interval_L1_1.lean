import PilotPrimeProductBasis
import ProductRange125158810626Interval_L0_1
namespace SmallGoldbach.ProductRange125158810626
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 125192365058 125196559362 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 125196559362 125200753666 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 125200753666 125204947970 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 125204947970 125209142274 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 125209142274 125213336578 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 125213336578 125217530882 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 125217530882 125221725186 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 125221725186 125225919490 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange125158810626
