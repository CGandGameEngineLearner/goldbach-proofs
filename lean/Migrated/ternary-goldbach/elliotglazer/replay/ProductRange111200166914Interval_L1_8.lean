import PilotPrimeProductBasis
import ProductRange111200166914Interval_L0_8
namespace SmallGoldbach.ProductRange111200166914
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c512 : Covered 111468602370 111472796674 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r512 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c520 : Covered 111472796674 111476990978 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r520 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c528 : Covered 111476990978 111481185282 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r528 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c536 : Covered 111481185282 111485379586 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r536 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c544 : Covered 111485379586 111489573890 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r544 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c552 : Covered 111489573890 111493768194 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r552 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c560 : Covered 111493768194 111497962498 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r560 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c568 : Covered 111497962498 111502156802 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r568 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange111200166914
