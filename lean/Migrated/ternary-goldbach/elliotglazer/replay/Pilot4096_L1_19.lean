module
public import LadderCheck
public import Pilot4096_L0_19
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2432 : Covers 99999756351315116037 99999758042627040257 := ranges rs2432 99999757942298509313 (prime_of_thm2B (R := 23841800199103) (k := 531369) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2448 : Covers 99999754757060165637 99999756451643646977 := ranges rs2448 99999756351315116033 (prime_of_thm2B (R := 23841799819783) (k := 151996) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2464 : Covers 99999753165028196357 99999754857388696577 := ranges rs2464 99999754757060165633 (prime_of_thm2B (R := 23841799439683) (k := 8160577) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2480 : Covers 99999751575806410757 99999753265356727297 := ranges rs2480 99999753165028196353 (prime_of_thm2B (R := 23841799060113) (k := 7781007) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2496 : Covers 99999749978321846277 99999751676134941697 := ranges rs2496 99999751575806410753 (prime_of_thm2B (R := 23841798681213) (k := 7402107) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2512 : Covers 99999748381256712197 99999750078650377217 := ranges rs2512 99999749978321846273 (prime_of_thm2B (R := 23841798300343) (k := 7021237) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2528 : Covers 99999746789056970757 99999748481585243137 := ranges rs2528 99999748381256712193 (prime_of_thm2B (R := 23841797919573) (k := 6640467) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2544 : Covers 99999745194550362117 99999746889385501697 := ranges rs2544 99999746789056970753 (prime_of_thm2B (R := 23841797539963) (k := 6260857) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
