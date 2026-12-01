import WideSource20
import PilotPrimeProductBasis
import WideProbe20Interval_L0_0
namespace SmallGoldbach.WideProbe20
open SmallGoldbach.PilotPrimeProduct
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem c0 : Covered 267429602306 267446379522 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c8 : Covered 267446379522 267463156738 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c16 : Covered 267463156738 267479933954 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c24 : Covered 267479933954 267496711170 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c32 : Covered 267496711170 267513488386 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c40 : Covered 267513488386 267530265602 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c48 : Covered 267530265602 267547042818 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem c56 : Covered 267547042818 267563820034 := checked_prime_product_interval (halo:=3200) WideSource20.certifiedSource sound r56 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.WideProbe20
