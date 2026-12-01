import WideSource22
import PilotPrimeProductBasis
import ProductRange210521285634Interval_L0_2
namespace SmallGoldbach.ProductRange210521285634
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c128 : Covered 211595027458 211662136322 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r128 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c136 : Covered 211662136322 211729245186 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r136 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c144 : Covered 211729245186 211796354050 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r144 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c152 : Covered 211796354050 211863462914 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r152 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c160 : Covered 211863462914 211930571778 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r160 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c168 : Covered 211930571778 211997680642 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r168 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c176 : Covered 211997680642 212064789506 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r176 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c184 : Covered 212064789506 212131898370 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r184 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange210521285634
