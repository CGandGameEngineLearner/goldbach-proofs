import PilotPrimeProductBasis
import ProductRange103683974146Interval_L0_2
namespace SmallGoldbach.ProductRange103683974146
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c128 : Covered 103751083010 103755277314 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c136 : Covered 103755277314 103759471618 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r136 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c144 : Covered 103759471618 103763665922 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r144 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c152 : Covered 103763665922 103767860226 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r152 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c160 : Covered 103767860226 103772054530 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r160 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c168 : Covered 103772054530 103776248834 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c176 : Covered 103776248834 103780443138 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r176 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c184 : Covered 103780443138 103784637442 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r184 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange103683974146
