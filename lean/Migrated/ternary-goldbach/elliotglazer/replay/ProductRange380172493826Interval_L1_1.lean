import WideSource22
import PilotPrimeProductBasis
import ProductRange380172493826Interval_L0_1
namespace SmallGoldbach.ProductRange380172493826
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 380709364738 380776473602 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 380776473602 380843582466 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 380843582466 380910691330 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 380910691330 380977800194 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 380977800194 381044909058 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 381044909058 381112017922 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 381112017922 381179126786 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 381179126786 381246235650 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange380172493826
