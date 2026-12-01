import PilotPrimeProductBasis
import ProductRange111200166914Interval_L0_0
namespace SmallGoldbach.ProductRange111200166914
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c0 : Covered 111200166914 111204361218 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c8 : Covered 111204361218 111208555522 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c16 : Covered 111208555522 111212749826 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c24 : Covered 111212749826 111216944130 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c32 : Covered 111216944130 111221138434 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c40 : Covered 111221138434 111225332738 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c48 : Covered 111225332738 111229527042 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c56 : Covered 111229527042 111233721346 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange111200166914
