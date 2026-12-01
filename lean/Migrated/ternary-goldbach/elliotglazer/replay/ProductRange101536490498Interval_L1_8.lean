import PilotPrimeProductBasis
import ProductRange101536490498Interval_L0_8
namespace SmallGoldbach.ProductRange101536490498
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c512 : Covered 101804925954 101809120258 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r512 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c520 : Covered 101809120258 101813314562 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r520 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c528 : Covered 101813314562 101817508866 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r528 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c536 : Covered 101817508866 101821703170 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r536 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c544 : Covered 101821703170 101825897474 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r544 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c552 : Covered 101825897474 101830091778 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r552 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c560 : Covered 101830091778 101834286082 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r560 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c568 : Covered 101834286082 101838480386 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r568 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange101536490498
