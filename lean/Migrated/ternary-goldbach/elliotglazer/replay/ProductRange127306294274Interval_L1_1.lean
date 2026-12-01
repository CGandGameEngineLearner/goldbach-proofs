import PilotPrimeProductBasis
import ProductRange127306294274Interval_L0_1
namespace SmallGoldbach.ProductRange127306294274
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 127339848706 127344043010 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 127344043010 127348237314 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 127348237314 127352431618 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 127352431618 127356625922 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 127356625922 127360820226 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 127360820226 127365014530 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 127365014530 127369208834 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 127369208834 127373403138 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange127306294274
