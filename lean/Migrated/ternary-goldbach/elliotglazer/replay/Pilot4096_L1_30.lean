module
public import LadderCheck
public import Pilot4096_L0_30
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3840 : Covers 99999616086784868357 99999617781032805377 := ranges rs3840 99999617680704274433 (prime_of_thm2B (R := 23841766758133) (k := 644835) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3856 : Covers 99999614496556449797 99999616187113399297 := ranges rs3856 99999616086784868353 (prime_of_thm2B (R := 23841766378113) (k := 264790) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3872 : Covers 99999612903350075397 99999614596884980737 := ranges rs3872 99999614496556449793 (prime_of_thm2B (R := 23841765998973) (k := 8274299) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3888 : Covers 99999611312744169477 99999613003678606337 := ranges rs3888 99999612903350075393 (prime_of_thm2B (R := 23841765619123) (k := 7894449) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3904 : Covers 99999609714085199877 99999611413072700417 := ranges rs3904 99999611312744169473 (prime_of_thm2B (R := 23841765239893) (k := 7515219) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3920 : Covers 99999608117649211397 99999609814413730817 := ranges rs3920 99999609714085199873 (prime_of_thm2B (R := 23841764858743) (k := 7134069) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3936 : Covers 99999606524023406597 99999608217977742337 := ranges rs3936 99999608117649211393 (prime_of_thm2B (R := 23841764478123) (k := 6753449) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3952 : Covers 99999604927922962437 99999606624351937537 := ranges rs3952 99999606524023406593 (prime_of_thm2B (R := 23841764098173) (k := 6373499) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
