import PilotPrimeProductBasis
import ProductRange116032005122Interval_L0_1
namespace SmallGoldbach.ProductRange116032005122
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c64 : Covered 116065559554 116069753858 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c72 : Covered 116069753858 116073948162 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c80 : Covered 116073948162 116078142466 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c88 : Covered 116078142466 116082336770 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r88 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c96 : Covered 116082336770 116086531074 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c104 : Covered 116086531074 116090725378 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c112 : Covered 116090725378 116094919682 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c120 : Covered 116094919682 116099113986 := checked_prime_product_interval (halo:=3200) Power10.certifiedSource sound r120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.ProductRange116032005122
