import PilotPrimeProductBasis
import ProductRange110663296002Interval_L0_0
namespace SmallGoldbach.ProductRange110663296002
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c0 : Covered 110663296002 110667490306 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c8 : Covered 110667490306 110671684610 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c16 : Covered 110671684610 110675878914 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c24 : Covered 110675878914 110680073218 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c32 : Covered 110680073218 110684267522 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c40 : Covered 110684267522 110688461826 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c48 : Covered 110688461826 110692656130 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c56 : Covered 110692656130 110696850434 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange110663296002
