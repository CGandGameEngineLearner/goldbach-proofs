import PilotPrimeProductBasis
import ProductRange110126425090Interval_L0_0
namespace SmallGoldbach.ProductRange110126425090
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c0 : Covered 110126425090 110130619394 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c8 : Covered 110130619394 110134813698 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c16 : Covered 110134813698 110139008002 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c24 : Covered 110139008002 110143202306 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c32 : Covered 110143202306 110147396610 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c40 : Covered 110147396610 110151590914 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c48 : Covered 110151590914 110155785218 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c56 : Covered 110155785218 110159979522 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange110126425090
