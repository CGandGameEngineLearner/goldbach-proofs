import PilotPrimeProductBasis
import ProductRange111200166914Interval_L0_2
namespace SmallGoldbach.ProductRange111200166914
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c128 : Covered 111267275778 111271470082 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c136 : Covered 111271470082 111275664386 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r136 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c144 : Covered 111275664386 111279858690 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r144 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c152 : Covered 111279858690 111284052994 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r152 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c160 : Covered 111284052994 111288247298 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r160 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c168 : Covered 111288247298 111292441602 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c176 : Covered 111292441602 111296635906 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r176 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c184 : Covered 111296635906 111300830210 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r184 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange111200166914
