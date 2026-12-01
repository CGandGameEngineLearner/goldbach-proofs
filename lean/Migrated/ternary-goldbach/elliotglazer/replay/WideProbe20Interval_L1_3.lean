import WideSource20
import PilotPrimeProductBasis
import WideProbe20Interval_L0_3
namespace SmallGoldbach.WideProbe20
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c192 : Covered 267832255490 267849032706 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r192 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c200 : Covered 267849032706 267865809922 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r200 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c208 : Covered 267865809922 267882587138 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r208 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c216 : Covered 267882587138 267899364354 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r216 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c224 : Covered 267899364354 267916141570 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r224 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c232 : Covered 267916141570 267932918786 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r232 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c240 : Covered 267932918786 267949696002 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r240 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c248 : Covered 267949696002 267966473218 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r248 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.WideProbe20
