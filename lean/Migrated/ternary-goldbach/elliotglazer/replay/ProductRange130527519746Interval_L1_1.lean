import PilotPrimeProductBasis
import ProductRange130527519746Interval_L0_1
namespace SmallGoldbach.ProductRange130527519746
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 130561074178 130565268482 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 130565268482 130569462786 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 130569462786 130573657090 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 130573657090 130577851394 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 130577851394 130582045698 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 130582045698 130586240002 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 130586240002 130590434306 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 130590434306 130594628610 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange130527519746
