import PilotPrimeProductBasis
import ProductRange130527519746Interval_L0_8
namespace SmallGoldbach.ProductRange130527519746
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c512 : Covered 130795955202 130800149506 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r512 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c520 : Covered 130800149506 130804343810 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r520 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c528 : Covered 130804343810 130808538114 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r528 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c536 : Covered 130808538114 130812732418 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r536 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c544 : Covered 130812732418 130816926722 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r544 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c552 : Covered 130816926722 130821121026 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r552 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c560 : Covered 130821121026 130825315330 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r560 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c568 : Covered 130825315330 130829509634 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r568 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange130527519746
