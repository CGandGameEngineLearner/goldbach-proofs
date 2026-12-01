import WideSource22
import PilotPrimeProductBasis
import WideProbe22Interval_L0_0
namespace SmallGoldbach.WideProbe22
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c0 : Covered 268503344130 268570452994 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c8 : Covered 268570452994 268637561858 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c16 : Covered 268637561858 268704670722 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c24 : Covered 268704670722 268771779586 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c32 : Covered 268771779586 268838888450 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c40 : Covered 268838888450 268905997314 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c48 : Covered 268905997314 268973106178 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c56 : Covered 268973106178 269040215042 := checked_prime_product_interval (halo:=3200) WideSource22.certifiedSource sound r56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.WideProbe22
