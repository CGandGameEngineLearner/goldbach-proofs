import PilotPrimeProductBasis
import ProductRange128380036098Interval_L0_2
namespace SmallGoldbach.ProductRange128380036098
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c128 : Covered 128447144962 128451339266 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c136 : Covered 128451339266 128455533570 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r136 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c144 : Covered 128455533570 128459727874 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r144 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c152 : Covered 128459727874 128463922178 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r152 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c160 : Covered 128463922178 128468116482 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r160 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c168 : Covered 128468116482 128472310786 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c176 : Covered 128472310786 128476505090 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r176 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c184 : Covered 128476505090 128480699394 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r184 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange128380036098
