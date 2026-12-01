import PilotPrimeProductBasis
import ProductRange110126425090Interval_L0_8
namespace SmallGoldbach.ProductRange110126425090
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c512 : Covered 110394860546 110399054850 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r512 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c520 : Covered 110399054850 110403249154 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r520 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c528 : Covered 110403249154 110407443458 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r528 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c536 : Covered 110407443458 110411637762 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r536 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c544 : Covered 110411637762 110415832066 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r544 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c552 : Covered 110415832066 110420026370 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r552 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c560 : Covered 110420026370 110424220674 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r560 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c568 : Covered 110424220674 110428414978 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r568 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange110126425090
