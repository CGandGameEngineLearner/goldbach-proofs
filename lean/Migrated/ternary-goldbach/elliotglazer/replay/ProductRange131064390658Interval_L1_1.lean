import PilotPrimeProductBasis
import ProductRange131064390658Interval_L0_1
namespace SmallGoldbach.ProductRange131064390658
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 131097945090 131102139394 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 131102139394 131106333698 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 131106333698 131110528002 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 131110528002 131114722306 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 131114722306 131118916610 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 131118916610 131123110914 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 131123110914 131127305218 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 131127305218 131131499522 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange131064390658
